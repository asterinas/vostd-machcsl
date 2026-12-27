import M0.Certificates.Family.Queries.Plan

/-! The length words of interrupts-extended vary with the CPU count.
Prove the three basic blocks for arbitrary length bytes. The observations
of a call are eight header bytes, two bounds and the writable cursor. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Property

local instance : Stack.Window := Stack.Window.deep

/-- A proposed instruction effect. The proof compares every effect to
the corresponding decoded site, with registers and memory still symbolic. -/
inductive Effect where
  | load (op : Load) (rd : Reg) (pos value : PAddr)
  | core (rd : Reg) (value : Value)
  | direct (rd : Reg) (value : Value)
  | store (addr : PAddr) (value : Value)
  | branch (taken : Bool) (target : PAddr)

def Effect.out (s : Model) : Effect → Model
  | .load _ rd _ v => {s with regs := s.regs.set rd (.lit v)}
  | .core rd v | .direct rd v => {s with regs := s.regs.set rd v}
  | .store a v => {s with cells := (Cell.mk (offset a) 8 v).put s.cells}
  | .branch .. => s

def Effect.permitted (h : Mask) : Effect → Bool
  | .load op _ pos _ => decide (h.outside pos.toNat op.width)
  | _ => true

def Effect.expected (d : Data) (pf : PAddr) (s : Model) (e : Effect) : Option (PAddr × Model) :=
  match e with
  | .load op rd a _ => (fetch d s.cells op (.ptr a)).bind fun x =>
      some (pf,⟨s.regs.set rd x,s.cells⟩)
  | .core rd v => (Regs.write pf s.regs rd (some v)).map fun q => (q.1,⟨q.2,s.cells⟩)
  | .direct .. => some (pf,e.out s)
  | .store a v => (put d s.cells .sd (.lit a) v).bind fun cs => some (pf,⟨s.regs,cs⟩)
  | .branch test dest => some (if test then dest else pf,s)

def Effect.valid (h : Mask) (d : Data) (e : Effect) : Bool :=
  e.permitted h && match e with
  | .load op _ a v => decide (fetch d [] op (.ptr a) = some (.lit v))
  | .core rd _ => decide (rd ≠ 0)
  | .store a _ => legal a 8 Stack.localBank && inStack a 8 &&
      (List.range 8).all fun j => d.writable (offset a + j)
  | .branch test _ => !test
  | .direct .. => true

theorem Effect.sound {h : Mask} {d : Data} {e : Effect} (ok : e.valid h d = true)
    (pf : PAddr) (s : Model) : e.expected d pf s = some (pf,e.out s) := by
  obtain ⟨_,ok⟩ := Bool.and_eq_true_iff.mp ok
  cases e with
  | load op rd a v =>
    have hit : fetch d s.cells op (.ptr a) = some (.lit v) :=
      of_decide_eq_true (p := fetch d [] op (.ptr a) = some (.lit v)) ok
    simp only [expected,hit,Option.bind_some,out]
  | core rd v =>
    have nz : rd ≠ 0 := of_decide_eq_true ok
    simp only [expected,Regs.write,ite_eq_left nz,Option.bind_some,Value.force_eq,Option.map_some,out]
  | direct => rfl
  | branch test dest =>
    have no : test = false := Bool.not_eq_true' _ |>.mp ok
    simp only [expected,no,Bool.false_eq_true,ite_false,out]
  | store a v =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨a,b⟩,c⟩ := ok
    rw [expected,put,ite_eq_left (by exact ⟨a,b,c⟩)]
    rfl

abbrev Observation := PAddr × Bool × Option (PAddr × Model)

/-- Compare both descriptions at each step under the same proposed
intermediate register file. An unequal list length always fails. -/
def observe (actual : Bool) (h : Mask) (d : Data) (pf : PAddr) :
    PAddr → Model → List Site → List Effect → List Observation
  | pc,s,[],[] => [(if actual then pc else pf,true,some (pf,s))]
  | pc,s,i::xs,e::es =>
    let npc := if es.isEmpty then pf else i.row.npc i.pc
    let item : Observation :=
      if actual then (i.pc,permits h s i.act,act d i.pc (i.row.npc i.pc) s i.act)
      else (pc,e.permitted h,e.expected d npc s)
    item :: observe actual h d pf npc (e.out s) xs es
  | _,_,_,_ => if actual then [] else [(0,false,none)]

def output (s : Model) (es : List Effect) := es.foldl (fun t e => e.out t) s

theorem observed {h : Mask} {d : Data} {pc pf : PAddr} {s : Model} {xs : List Site}
    {es : List Effect}
    (code : observe true h d pf pc s xs es = observe false h d pf pc s xs es)
    (ok : es.all (Effect.valid h d) = true) :
    Family.sites h d pc s xs = some (pf,output s es) := by
  induction xs generalizing pc s es with
  | nil =>
    cases es with
    | cons => contradiction
    | nil =>
      have eq : pc = pf := congrArg Prod.fst (List.cons.inj code).1
      subst pc
      rfl
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [observe,observe] at code
      obtain ⟨pair,tail⟩ := List.cons.inj code
      have head : i.pc = pc ∧ permits h s i.act = e.permitted h ∧
          act d i.pc (i.row.npc i.pc) s i.act =
            e.expected d (if es.isEmpty then pf else i.row.npc i.pc) s := by
        simpa only [ite_true,ite_false,Bool.false_eq_true,Prod.mk.injEq] using pair
      obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
      rw [Family.sites,ite_eq_left ⟨head.1.symm,head.2.1.trans (Bool.and_eq_true_iff.mp valid).1⟩,
        head.2.2,Effect.sound valid,Option.bind_some]
      exact ih tail rest

structure Header where
  pos : PAddr
  cursor : PAddr
  left : PAddr
  tree : PAddr
  a : PAddr
  b : PAddr
  c : PAddr
  d : PAddr

namespace Header

def seed (z : Header) (s : Model) : Model :=
  {s with regs := s.regs |>.set 10 (.ptr z.pos) |>.set 11 (.lit z.cursor)
    |>.set 12 (.lit z.tree) |>.set 14 (.lit z.left)}

def len (z : Header) :=
  let w := ((z.d <<< 24) ||| (z.c <<< 16)) ||| ((z.b <<< 8) ||| z.a)
  let swap := ((w <<< 24) ||| ((z.c <<< 8) ||| (z.d &&& 255))) ||| ((w &&& 65280) <<< 8)
  (swap <<< 32) >>> 32

def remaining (z : Header) := z.left + (-12)
def padded (z : Header) := (z.len + 3) &&& 8589934588

def sizeSteps (z : Header) : List Effect :=
  let hi := (z.b <<< 8) ||| z.a
  let lo := (z.d <<< 24) ||| (z.c <<< 16)
  let w := lo ||| hi
  let v := (z.c <<< 8) ||| (z.d &&& 255)
  let l := (w <<< 24) ||| v
  let swap := l ||| ((w &&& 65280) <<< 8)
  [.load .lbu 13 (z.pos+5) z.b, .load .lbu 15 (z.pos+6) z.c,
   .load .lbu 16 (z.pos+4) z.a, .load .lb 17 (z.pos+7) z.d,
   .core 5 (.lit 65536), .core 13 (.lit (z.b <<< 8)), .core 6 (.lit (z.c <<< 16)),
   .core 16 (.lit hi), .core 13 (.lit (z.d <<< 24)), .core 6 (.lit lo),
   .core 13 (.lit 65280), .core 17 (.lit (z.d &&& 255)), .core 16 (.lit w),
   .core 15 (.lit (z.c <<< 8)), .core 5 (.lit (w <<< 24)), .core 16 (.lit (w &&& 65280)),
   .core 15 (.lit v), .core 16 (.lit ((w &&& 65280) <<< 8)), .core 15 (.lit l),
   .core 15 (.lit swap), .core 15 (.lit (swap <<< 32)), .core 14 (.lit z.remaining),
   .core 9 (.lit z.len), .branch (z.remaining.ult z.len) 0xffffffff80272eca]

def nameSteps (z : Header) : List Effect :=
  [.load .lbu 15 (z.pos+9) 0, .load .lbu 16 (z.pos+10) 1,
   .load .lbu 17 (z.pos+8) 0, .load .lb 5 (z.pos+11) 11,
   .core 15 (.lit 0), .core 6 (.lit 65536), .core 17 (.lit 0),
   .core 15 (.lit (11 <<< 24)), .core 6 (.lit 0xb010000), .core 15 (.lit 1),
   .core 17 (.lit 0xb010000), .core 6 (.lit (1 <<< 33)), .core 5 (.lit 11),
   .core 16 (.lit 256), .core 16 (.lit 267), .core 13 (.lit 0),
   .core 17 (.lit (0xb010000 <<< 24)), .core 5 (.lit 0), .core 13 (.lit (z.len+3)),
   .core 6 (.lit 8589934588), .core 16 (.lit ((0xb010000 <<< 24) ||| 267)),
   .core 13 (.lit z.padded), .core 18 (.ptr (z.pos+12)),
   .core 10 (.lit ((0xb010000 <<< 24) ||| 267)),
   .branch (z.remaining.ult z.padded) 0xffffffff80272e94]

def cursorSteps (z : Header) : List Effect :=
  let pos := z.pos + 12 + z.padded
  let rest := z.remaining - z.padded
  let underflow : PAddr := if z.remaining.ult rest then 1 else 0
  let mask := underflow + (-1)
  [.core 15 (.ptr pos), .core 13 (.lit rest), .direct 14 (.lit underflow),
   .core 14 (.lit mask), .core 13 (.lit (rest &&& mask)), .core 10 (.lit (267 <<< 32)),
   .store (z.cursor+0) (.ptr pos), .store (z.cursor+8) (.lit (rest &&& mask)),
   .core 11 (.lit 267), .core 10 (.lit (0+z.tree)), .core 1 (.lit 0xffffffff80272eac),
   .direct 1 (.lit 0xffffffff80272eb4)]

def pc : PAddr := 0xffffffff80272de2
def pcName : PAddr := 0xffffffff80272e36
def pcCursor : PAddr := 0xffffffff80272e90
def resume : PAddr := 0xffffffff80272774

def afterSize (z : Header) (s : Model) := output (z.seed s) z.sizeSteps
def afterName (z : Header) (s : Model) := output (z.afterSize s) z.nameSteps
def finish (z : Header) (s : Model) := output (z.afterName s) z.cursorSteps

variable (z : Header) (s : Model) (h : Mask) (d : Data)

set_option maxHeartbeats 32000000 in
theorem size_ok (ok : z.sizeSteps.all (Effect.valid h d) = true) :
    Family.step h d pc (z.seed s) = some (pcName,z.afterSize s) := by
  exact observed (xs := Blocks.b422.sites.getD []) (pc := pc) (s := z.seed s)
    (pf := pcName) (by kernel_rfl) ok

def nameInput (z : Header) (s : Model) : Model :=
  {s with regs := s.regs |>.set 9 (.lit z.len) |>.set 10 (.ptr z.pos)
    |>.set 13 (.lit 65280) |>.set 14 (.lit z.remaining)}

theorem restore (a : s.regs 9 = .lit z.len) (b : s.regs 10 = .ptr z.pos)
    (c : s.regs 13 = .lit 65280) (d : s.regs 14 = .lit z.remaining) : z.nameInput s = s := by
  have same (r : Regs) (k : Reg) (v : Value) (eq : r k = v) : r.set k v = r := by
    subst v
    funext a
    simp only [Regs.set]
    split
    · subst a; rfl
    rfl
  unfold nameInput
  rw [same _ 9 _ a,same _ 10 _ b,same _ 13 _ c,same _ 14 _ d]

theorem nameInput_eq : z.nameInput (z.afterSize s) = z.afterSize s :=
  restore z (z.afterSize s) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

set_option maxHeartbeats 32000000 in
theorem name_body (ok : z.nameSteps.all (Effect.valid h d) = true) :
    Family.step h d pcName (z.nameInput s) =
      some (pcCursor,output (z.nameInput s) z.nameSteps) := by
  exact observed (xs := Blocks.b423.sites.getD []) (pc := pcName) (s := z.nameInput s)
    (pf := pcCursor) (by kernel_rfl) ok

theorem name_ok (ok : z.nameSteps.all (Effect.valid h d) = true) :
    Family.step h d pcName (z.afterSize s) = some (pcCursor,z.afterName s) := by
  have step := z.name_body (z.afterSize s) h d ok
  rw [nameInput_eq] at step
  exact step

set_option maxHeartbeats 32000000 in
theorem cursor_ok (ok : z.cursorSteps.all (Effect.valid h d) = true) :
    Family.step h d pcCursor (z.afterName s) = some (resume,z.finish s) := by
  exact observed (xs := Blocks.b424.sites.getD []) (pc := pcCursor) (s := z.afterName s)
    (pf := resume) (by kernel_rfl) ok

end Header

/-- Extract the symbolic inputs. Full equality with the incoming state
is required before using the formula. -/
def header (dt : File) (s : Model) : Header :=
  let a := match s.regs.get 10 with | .ptr p => p | _ => 0
  let lit (r : Reg) := ((s.regs.get r).literal).getD 0
  let byte (i : Nat) := BitVec.ofNat 8 (dt.byte (a.toNat + i))
  ⟨a,lit 11,lit 14,lit 12,(byte 4).setWidth 64,(byte 5).setWidth 64,
    (byte 6).setWidth 64,(byte 7).signExtend 64⟩

def plan (dt : File) (d : Data) : Plan dt d 3 where
  apply c :=
    let z := header dt c.model
    let check := Effect.valid (scanMask dt) d
    if ISA.same c (Cut.freeze Header.pc (z.seed c.model)) &&
        z.sizeSteps.all check && z.nameSteps.all check && z.cursorSteps.all check
    then some (Cut.freeze Header.resume (z.finish c.model))
    else none
  sound := by
    intro c t ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i good
    obtain ⟨abc,cursor⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨ab,name⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨start,size⟩ := Bool.and_eq_true_iff.mp ab
    let z := header dt c.model
    have first := z.size_ok c.model _ _ size
    have second := z.name_ok c.model _ _ name
    have last := z.cursor_ok c.model _ _ cursor
    cases ok
    have advance : Family.advance (scanMask dt) d (Cut.freeze Header.pc (z.seed c.model)) 3 =
        some (Cut.freeze Header.resume (z.finish c.model)) := by
      unfold Family.advance
      rw [Cut.thaw]
      change (Family.run _ _ Header.pc _ _).map _ = _
      rw [Family.run,first,Option.bind_some,Family.run,second,Option.bind_some,
        Family.run,last,Option.bind_some]
      rfl
    exact (congrArg (fun u => Family.advance (scanMask dt) d u 3) (ISA.same_eq start)).trans advance

end Property
end M0.Runtime.Reloc.Family.Queries
