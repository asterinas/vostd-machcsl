import M0.Runtime.Metadata.Borrow.PageEntry.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Code
import M0.Runtime.Kspace.Table.DirectMap.Select
import M0.Runtime.Kspace.Table.DirectMap.Loop.Proof
import M0.Runtime.Kspace.Table.DirectMap.Preserve
import M0.Runtime.Kspace.Table.Clear.Spec

/-! Mapping starts at an offset within the cursor range. The level encoded
in the request must fit under the active guard. A smaller page branches to
the descent path before inspecting an entry at the current level. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit : PAddr} {l : Depth} {m n : Memory}

def sp (d : Nat) := Stack.addr (d-160)
def slots : Saves := (Callee.Frame.slots 160).take 12

def Saved (d : Nat) (r : RegMap) (m : Memory) : Prop :=
  ∀ c ∈ slots, Read imageBank m (sp d + c.2.signExtend 64) 8 (r.get c.1)

structure RequestFor (m : Memory) (d : Nat) (page : Page) (pa : PAddr)
    (exec : Bool := false) : Prop where
  present : Read imageBank m (Stack.addr d + 208) 1 1
  level : Read imageBank m (Stack.addr d + 209) 1 page.level
  flags : Read imageBank m (Stack.addr d + 210) 2 (PageEntry.attributes exec)
  kind : Read imageBank m (Stack.addr d + 212) 1 2
  address : Read imageBank m (Stack.addr d + 216) 8 pa

abbrev Request (m : Memory) (d : Nat) (limit : PAddr) (pa : PAddr := 0)
    (page : Page := .large (first limit)) := RequestFor m d page pa

/-- Physical source, virtual destination and exclusive end are independent.
The live level may differ from the guard level after a descent. -/
structure CursorFields (m : Memory) (d : Nat) (va last : PAddr) (live guard : Page) : Prop where
  start : Read imageBank m (Stack.addr d + 48 + 80) 8 va
  stop : Read imageBank m (Stack.addr d + 48 + 96) 8 last
  level : Read imageBank m (Stack.addr d + 48 + 104) 1 live.level
  current : Read imageBank m (Stack.addr d + 48 + 105) 1 guard.level

structure CursorInput (s : State) (d : Nat) (pa va last : PAddr) (page live guard : Page)
    (exec : Bool := false) :
    Prop where
  room : Cursor.Room d
  depth : 160 ≤ d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  cursor : s.regs.get 10 = Stack.addr d + 48
  arg : s.regs.get 11 = Stack.addr d + 208
  request : RequestFor s.mem d page pa exec
  fields : CursorFields s.mem d va last live guard
  forward : va.ult last = true
  fit : page.Fits pa va (last - va)
  bound : page.tag ≤ guard.tag

structure CursorPost (s t : State) (d : Nat) (pa va last : PAddr) (page live guard : Page)
    (exec : Bool := false) :
    Prop where
  cursor : t.regs.get 8 = Stack.addr d + 48
  tag : t.regs.get 21 = page.tag
  current : t.regs.get 11 = live.tag
  factor : t.regs.get 20 = page.factor
  bias : t.regs.get 22 = Clear.delta
  stack : t.regs.get 2 = sp d
  arg : t.regs.get 9 = Stack.addr d + 208
  start : t.regs.get 10 = va
  size : t.regs.get 12 = last - va
  keeps : ∀ k : BitVec 5, k ∉ [2,8,9,10,11,12,13,14,20,21,22] →
    t.regs.get k = s.regs.get k
  fields : CursorFields t.mem d va last live guard
  request : RequestFor t.mem d page pa exec
  saved : Saved d s.regs t.mem
  aligned : Read imageBank t.mem (sp d) 8 0
  space : Walk.StackSpace t.mem
  edits : ∃ m, Writes s.mem m (physical (sp d + 64)) 96 ∧ Writes m t.mem (physical (sp d)) 8
  writes : Writes s.mem t.mem (physical (sp d)) 160

/-- Mapping observes only the cursor endpoints and two bytes. The live
level may have changed since the lock was acquired. The original guard
still bounds the requested page size. -/
structure Fields (m : Memory) (d : Nat) (limit pa : PAddr) (live : Page) (guard : Depth) : Prop where
  start : Read imageBank m (Stack.addr d + 48 + 80) 8 (direct pa)
  stop : Read imageBank m (Stack.addr d + 48 + 96) 8 (direct limit)
  level : Read imageBank m (Stack.addr d + 48 + 104) 1 live.level
  current : Read imageBank m (Stack.addr d + 48 + 105) 1 guard.level

variable {pa : PAddr} {page live : Page} {guard : Depth}

theorem firstLevel (limit : PAddr) : (first limit).level = Cursor.Lock.byteLevel limit := by
  unfold first Cursor.Lock.byteLevel Cursor.level
  split <;> rfl

theorem Fields.ofObject
    (obj : Cursor.New.Return.Object m a limit d (Stack.addr d + 48) (direct pa)) :
    Fields m d limit pa (.large (first limit)) (first limit) :=
  ⟨obj.start,obj.stop,by rw [Page.level,firstLevel]; exact obj.level,
    by rw [firstLevel]; exact obj.current⟩

structure ReadyFor (s : State) (d : Nat) (limit pa : PAddr) (page live : Page) (guard : Depth) :
    Prop where
  room : Cursor.Room d
  depth : 160 ≤ d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  cursor : s.regs.get 10 = Stack.addr d + 48
  arg : s.regs.get 11 = Stack.addr d + 208
  request : RequestFor s.mem d page pa
  fields : Fields s.mem d limit pa live guard
  forward : (direct pa).ult (direct limit) = true
  fit : page.Fits pa (direct pa) (limit - pa)
  bound : page.tag ≤ guard.tag

theorem directRemaining (limit pa : PAddr) : direct limit - direct pa = limit - pa := by
  change (0xffff800000000000 : PAddr) + limit - (0xffff800000000000 + pa) = limit - pa
  rw [← BitVec.sub_sub,BitVec.add_comm _ limit,BitVec.add_sub_cancel]

theorem Fields.general (h : Fields m d limit pa live guard) :
    CursorFields m d (direct pa) (direct limit) live (.large guard) :=
  ⟨h.start,h.stop,h.level,h.current⟩

theorem CursorFields.linear (h : CursorFields m d (direct pa) (direct limit) live (.large guard)) :
    Fields m d limit pa live guard :=
  ⟨h.start,h.stop,h.level,h.current⟩

theorem ReadyFor.general (h : ReadyFor s d limit pa page live guard) :
    CursorInput s d pa (direct pa) (direct limit) page live (.large guard) :=
  ⟨h.room,h.depth,h.space,h.stack,h.cursor,h.arg,h.request,h.fields.general,h.forward,
    by rw [directRemaining]; exact h.fit,h.bound⟩

structure Ready (s : State) (a : PAddr) (d : Nat) (limit : PAddr) (pa : PAddr := 0)
    (page : Page := .large (first limit)) : Prop where
  room : Cursor.Room d
  range : Cursor.Range limit
  depth : 160 ≤ d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  cursor : s.regs.get 10 = Stack.addr d + 48
  arg : s.regs.get 11 = Stack.addr d + 208
  request : Request s.mem d limit pa page
  object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa)
  forward : (direct pa).ult (direct limit) = true
  fit : page.Fits pa (direct pa) (limit - pa)
  bound : page.tag ≤ (first limit).tag

abbrev ReadyAt (s : State) (a : PAddr) (d : Nat) (limit pa : PAddr) (page : Page) :=
  Ready s a d limit pa page

theorem Ready.toReadyFor (h : Ready s a d limit pa page) :
    ReadyFor s d limit pa page (.large (first limit)) (first limit) :=
  ⟨h.room,h.depth,h.space,h.stack,h.cursor,h.arg,h.request,.ofObject h.object,
    h.forward,h.fit,h.bound⟩

theorem levelBound {pa n : PAddr} {page : Page} (range : Loop.Range limit pa n)
    (fit : page.Fits pa (direct pa) n) : page.tag ≤ (first limit).tag := by
  have len := (Page.fits_iff.mp fit).1
  have total := range.account
  unfold first
  split
  · cases page with
    | base => decide +kernel
    | large l => cases l <;> decide +kernel
  rename_i narrow
  simp only [Cursor.wide,decide_eq_true_eq] at narrow
  cases page with
  | base => decide +kernel
  | large l =>
    cases l with
    | second | third => decide +kernel
    | fourth =>
      change 2^39 ≤ n.toNat at len
      omega

theorem fromRequestFor {pa n : PAddr} {page : Page} (room : Cursor.Room d) (range : Loop.Range limit pa n)
    (depth : 160 ≤ d) (more : n ≠ 0)
    (same : Loop.selected pa n = page)
    (post : Invoke.Next.Post u s d pa (direct pa) n page)
    (fields : Fields s.mem d limit pa live guard) (bound : page.tag ≤ guard.tag) :
    ReadyFor s d limit pa page live guard := by
  have fit : page.Fits pa (direct pa) n := by
    rw [← same]
    exact largest_fits (range.base more)
  refine ⟨room,depth,post.space,post.stack,post.cursor,post.arg,
    ⟨post.present,post.level,post.flags,post.kind,post.address⟩,fields,?_,?_,bound⟩
  · rw [BitVec.ult_iff_toNat_lt,range.address,range.bounds.endAt]
    have pos : n.toNat ≠ 0 := fun eq => more (BitVec.eq_of_toNat_eq eq)
    have := range.account
    omega
  have rest : limit - pa = n := by
    have := range.account
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega
  rw [rest]
  exact fit

theorem fromRequestAt {pa n : PAddr} {page : Page} (room : Cursor.Room d) (range : Loop.Range limit pa n)
    (depth : 160 ≤ d) (more : n ≠ 0)
    (same : Loop.selected pa n = page)
    (post : Invoke.Next.Post u s d pa (direct pa) n page)
    (object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa)) :
    ReadyAt s a d limit pa page := by
  have fit : page.Fits pa (direct pa) n := by
    rw [← same]
    exact largest_fits (range.base more)
  have h := fromRequestFor room range depth more same post (.ofObject object) (levelBound range fit)
  exact ⟨h.room,range.bounds,h.depth,h.space,h.stack,h.cursor,h.arg,h.request,object,
    h.forward,h.fit,h.bound⟩

theorem fromRequest {pa n : PAddr} (room : Cursor.Room d) (range : Loop.Range limit pa n)
    (depth : 160 ≤ d) (more : n ≠ 0)
    (same : Loop.selected pa n = .large (first limit))
    (post : Invoke.Next.Post u s d pa (direct pa) n (.large (first limit)))
    (object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa)) :
    Ready s a d limit pa :=
  fromRequestAt room range depth more same post object

theorem fromInvoke (room : Cursor.Room d) (range : Cursor.Range limit) (depth : 160 ≤ d)
    (post : Invoke.Post u s d limit (first limit))
    (object : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48)) :
    Ready s a d limit :=
  fromRequest (pa := 0) (n := limit) room ⟨range,by simp,by decide⟩ depth
    (by intro h; have := range.low; rw [h] at this; contradiction)
    (initialPage range) post object

structure PostFor (s t : State) (d : Nat) (limit pa : PAddr) (page live : Page) (guard : Depth) :
    Prop where
  cursor : t.regs.get 8 = Stack.addr d + 48
  tag : t.regs.get 21 = page.tag
  current : t.regs.get 11 = live.tag
  factor : t.regs.get 20 = page.factor
  bias : t.regs.get 22 = Clear.delta
  stack : t.regs.get 2 = sp d
  arg : t.regs.get 9 = Stack.addr d + 208
  start : t.regs.get 10 = direct pa
  size : t.regs.get 12 = limit - pa
  keeps : ∀ k : BitVec 5, k ∉ [2,8,9,10,11,12,13,14,20,21,22] →
    t.regs.get k = s.regs.get k
  fields : Fields t.mem d limit pa live guard
  request : Request t.mem d limit pa page
  saved : Saved d s.regs t.mem
  aligned : Read imageBank t.mem (sp d) 8 0
  space : Walk.StackSpace t.mem
  edits : ∃ m, Writes s.mem m (physical (sp d + 64)) 96 ∧ Writes m t.mem (physical (sp d)) 8
  writes : Writes s.mem t.mem (physical (sp d)) 160

theorem CursorPost.linear
    (h : CursorPost s t d pa (direct pa) (direct limit) page live (.large guard)) :
    PostFor s t d limit pa page live guard :=
  ⟨h.cursor,h.tag,h.current,h.factor,h.bias,h.stack,h.arg,h.start,
    h.size.trans (directRemaining limit pa),h.keeps,h.fields.linear,h.request,h.saved,
    h.aligned,h.space,h.edits,h.writes⟩

structure PostAt (s t : State) (a : PAddr) (d : Nat) (limit pa : PAddr) (page : Page) : Prop where
  cursor : t.regs.get 8 = Stack.addr d + 48
  tag : t.regs.get 21 = page.tag
  current : t.regs.get 11 = Cursor.level limit
  factor : t.regs.get 20 = page.factor
  bias : t.regs.get 22 = Clear.delta
  stack : t.regs.get 2 = sp d
  arg : t.regs.get 9 = Stack.addr d + 208
  start : t.regs.get 10 = direct pa
  size : t.regs.get 12 = limit - pa
  keeps : ∀ k : BitVec 5, k ∉ [2,8,9,10,11,12,13,14,20,21,22] →
    t.regs.get k = s.regs.get k
  object : Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48) (direct pa)
  request : Request t.mem d limit pa page
  saved : Saved d s.regs t.mem
  aligned : Read imageBank t.mem (sp d) 8 0
  space : Walk.StackSpace t.mem
  edits : ∃ m, Writes s.mem m (physical (sp d + 64)) 96 ∧ Writes m t.mem (physical (sp d)) 8
  writes : Writes s.mem t.mem (physical (sp d)) 160

abbrev Post (s t : State) (a : PAddr) (d : Nat) (limit : PAddr) (pa : PAddr := 0) :=
  PostAt s t a d limit pa (.large (first limit))

theorem firstTag (limit : PAddr) : (first limit).tag = Cursor.level limit := by
  unfold first Cursor.level
  split <;> rfl

theorem PostAt.level {pa : PAddr} (h : Post s t a d limit pa) :
    t.regs.get 21 = Cursor.level limit :=
  h.tag.trans (firstTag limit)

def targetFor (live page : Page) := if page.tag = live.tag then exitPC else anotherPC

theorem targetFor_same (page : Page) : targetFor page page = exitPC := ite_eq_left rfl

def cursorContract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (pa va last : PAddr) (page live guard : Page)
    (exec : Bool := false) :
    Binary.Contract GF where
  entry := entry
  exitPC := targetFor live page
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜CursorPost s t d pa va last page live guard exec⌝ ∗ t.own cpu

def contractFor [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (limit pa : PAddr) (page live : Page) (guard : Depth) :
    Binary.Contract GF where
  entry := entry
  exitPC := targetFor live page
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostFor s t d limit pa page live guard⌝ ∗ t.own cpu

def target (limit : PAddr) (page : Page) :=
  if page.tag = (first limit).tag then exitPC else anotherPC

theorem target_same (limit : PAddr) : target limit (.large (first limit)) = exitPC :=
  ite_eq_left rfl

theorem target_base (limit : PAddr) : target limit .base = anotherPC := by
  unfold target first
  by_cases h : Cursor.wide limit = true <;> simp only [h,↓reduceIte] <;> decide +kernel

theorem target_second (limit : PAddr) : target limit (.large .second) = anotherPC := by
  unfold target first
  by_cases h : Cursor.wide limit = true <;> simp only [h,↓reduceIte] <;> decide +kernel

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) (limit pa : PAddr) (page : Page) : Binary.Contract GF where
  entry := entry
  exitPC := target limit page
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostAt s t a d limit pa page⌝ ∗ t.own cpu

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (d : Nat) (limit : PAddr) (pa : PAddr := 0) : Binary.Contract GF :=
  { contractAt cpu s a d limit pa (.large (first limit)) with exitPC := exitPC }

end M0.Runtime.Kspace.Table.DirectMap.Enter
