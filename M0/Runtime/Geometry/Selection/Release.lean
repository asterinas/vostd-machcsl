import M0.Runtime.Geometry.Selection.Setup

/-! Publish the two selected ranges and both cursors. A nonempty
high range triggers a second level test before the release store. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early
open M0.Regions.Normalize M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Selection

private def fixRegs (r : RegMap) (a z u w : Addr) :=
  let t := (((r.set 2 Allocator.sp).set 8 KA.allocator).set 9 u).set 10 w
  (((t.set 12 u).set 13 z).set 14 a).set 18 w

private def lock (f : Bytes) : Bytes :=
  fun j => if j < 4 then Publish.bytes 1 j else f j

private def project (Q : Bytes → Memory → Prop) (s : Early.State) : Prop :=
  match s.mem with
  | a :: f :: d :: rest =>
    if checkWord (s.regs.get 2) KernelInit.linked.second &&
       checkWord a.base (phys Allocator.sp) && a.len == 0xa0 &&
       checkWord f.base Allocator.lockPA && f.len == 4 &&
       checkWord d.base (Allocator.lockPA + 8) && d.len == 56 &&
       (List.range 4).all (fun i => f.bytes i == Publish.bytes 0 i)
    then Q d.bytes rest
    else False
  | _ => False

private def stack (xs : Bytes) (a z u w : Addr) :=
  let sp := write (write xs 0 8 a) 8 8 z
  write (write sp 16 8 u) 24 8 w

private def output (d : Bytes) (a z u w : Addr) :=
  let d := write (write (write d 0 8 1) 8 8 a) 16 8 z
  let d := write (write d 24 8 u) 32 8 w
  write (write d 40 8 a) 48 8 u


private def regsD (r : RegMap) (a z u w : Addr) :=
  ((((((r.set 8 KA.allocator).set 9 u).set 18 w).set 10 a).set 11 z).set 12 1)
private def memD (xs f d : Bytes) (m : Memory) : Memory :=
  ⟨phys Allocator.sp,0xa0,xs⟩ ::
    ⟨Allocator.lockPA,4,f⟩ :: ⟨Allocator.lockPA + 8,56,d⟩ :: m

private theorem store {r : RegMap} {xs f d : Bytes} {m : Memory} {i : Site}
    {rest : List Site} {pc : Addr} (rt : Reg) (off : Nat) (npc : Addr) (v : Addr)
    (hp : pc = i.pc) (ha : i.act = .store .sd 8 rt (BitVec.ofNat 12 (8 + off)))
    (hn : i.row.npc i.pc = npc) (hs : r.get 8 = KA.allocator) (hv : r.get rt = v)
    (hl : legal (KA.allocator + BitVec.signExtend 64 (BitVec.ofNat 12 (8+off))) 8 = true)
    (hc :
      let a := physical (KA.allocator + BitVec.signExtend 64 (BitVec.ofNat 12 (8+off)))
      (Span.mk (phys Allocator.sp) 0xa0 (fun _ => 0)).covers a 8 = false ∧
      (Span.mk Allocator.lockPA 4 (fun _ => 0)).covers a 8 = false ∧
      (Span.mk (Allocator.lockPA + 8) 56 (fun _ => 0)).covers a 8 = true ∧
      (Span.mk (Allocator.lockPA + 8) 56 (fun _ => 0)).offset a = off) :
    Early.run pc ⟨r,memD xs f d m⟩ (i :: rest) =
      Early.run npc ⟨r,memD xs f (write d off 8 v) m⟩ rest := by
  let a := physical (KA.allocator + BitVec.signExtend 64 (BitVec.ofNat 12 (8+off)))
  change (Span.mk (phys Allocator.sp) 0xa0 xs).covers a 8 = false ∧
    (Span.mk Allocator.lockPA 4 f).covers a 8 = false ∧
    (Span.mk (Allocator.lockPA + 8) 56 d).covers a 8 = true ∧
    (Span.mk (Allocator.lockPA + 8) 56 d).offset a = off at hc
  obtain ⟨h1,h2,h3,h4⟩ := hc
  unfold a at *
  rw [Early.run,ite_eq_left hp,ha,hn]
  simp only [Act.run, Store.run, Store.width, Store.value, withWord_eq, applyWord_eq, hs, hv,
    hl, ite_true,memD,Early.access,h1,h2,h3,h4,Span.set,Bool.false_eq_true,ite_false,Option.map_some,Option.bind_some]

private theorem storeOutput (r : RegMap) (a z u w : Addr) (xs f d : Bytes) (m : Memory) :
    Early.run (rv_pc% KA.allocatorInit [181]) ⟨regsD r a z u w, memD xs f d m⟩
      ((Allocator.Sites.allocatorInit_at178.drop 3).take 7) =
      some ((rv_pc% KA.allocatorInit [188]), ⟨regsD r a z u w,memD xs f (output d a z u w) m⟩) := by
  rw [show ((Allocator.Sites.allocatorInit_at178.drop 3).take 7) =
      [Allocator.Sites.allocatorInit_at178[3],Allocator.Sites.allocatorInit_at178[4],Allocator.Sites.allocatorInit_at178[5],
       Allocator.Sites.allocatorInit_at178[6],Allocator.Sites.allocatorInit_at178[7],Allocator.Sites.allocatorInit_at178[8],
       Allocator.Sites.allocatorInit_at178[9]] by rfl]
  refine Eq.trans (store 12 0 (rv_pc% KA.allocatorInit [182]) 1
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 10 8 (rv_pc% KA.allocatorInit [183]) a
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 11 16 (rv_pc% KA.allocatorInit [184]) z
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 9 24 (rv_pc% KA.allocatorInit [185]) u
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 18 32 (rv_pc% KA.allocatorInit [186]) w
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 10 40 (rv_pc% KA.allocatorInit [187]) a
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 9 48 (rv_pc% KA.allocatorInit [188]) u
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  rfl

private theorem storeStack (r : RegMap) (a z u w : Addr) (xs f d : Bytes) (m : Memory) :
    Early.run splitPC ⟨fixRegs r a z u w, memD xs f d m⟩ (Allocator.Sites.allocatorInit_at102.take 4) =
      some ((rv_pc% KA.allocatorInit [106]), ⟨fixRegs r a z u w,memD (stack xs a z u w) f d m⟩) := by
  rw [show Allocator.Sites.allocatorInit_at102.take 4 =
      [Allocator.Sites.allocatorInit_at102[0],Allocator.Sites.allocatorInit_at102[1],Allocator.Sites.allocatorInit_at102[2],
       Allocator.Sites.allocatorInit_at102[3]] by rfl]
  unfold memD
  refine Eq.trans (run_store .sd 2 14 0 (Allocator.sp + 0)
    (rv_pc% KA.allocatorInit [103]) 0 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  refine Eq.trans (run_store .sd 2 13 8 (Allocator.sp + 8)
    (rv_pc% KA.allocatorInit [104]) 8 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  refine Eq.trans (run_store .sd 2 12 16 (Allocator.sp + 16)
    (rv_pc% KA.allocatorInit [105]) 16 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  refine Eq.trans (run_store .sd 2 10 24 (Allocator.sp + 24)
    (rv_pc% KA.allocatorInit [106]) 24 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  rfl

private def midPC := rv_pc% KA.allocatorInit [106]
private def mid (high : Bool) :=
  (Allocator.Sites.allocatorInit_at102.drop 4) ++ Allocator.Sites.allocatorInit_at109 ++ Allocator.Sites.allocatorInit_at142 ++
    (if high then highLog else [])

private def loaded (s : Early.State) (m : Memory) (u w : Addr) : Prop :=
  s.regs.get 2 = Allocator.sp ∧ s.regs.get 8 = KA.allocator ∧ s.regs.get 9 = u ∧
  s.regs.get 18 = w ∧ s.mem = m

private theorem skipLog (high : Bool) (r : RegMap) (a z u w : Addr) (xs f d vs : Bytes) :
    let m := memD xs f d (Allocator.tableMem vs)
    obligations (fun pc => pc == (rv_pc% KA.allocatorInit [142])) (rv_pc% KA.allocatorInit [178])
      (fun s => loaded s m u w) midPC ⟨fixRegs r a z u w,m⟩ (mid high) =
      (bcond .BGEU u w = !high ∧ Allocator.sp = Allocator.sp ∧ KA.allocator = KA.allocator ∧
        u = u ∧ w = w ∧ m = m) := by
  dsimp only
  cases high <;> kernel_rfl

private theorem restore (r : RegMap) (xs f d vs : Bytes) (Q : Bytes → Memory → Prop) :
    obligations (fun _ => false) Allocator.retPC (project Q) (rv_pc% KA.allocatorInit [188])
      ⟨(r.set 2 Allocator.sp).set 8 KA.allocator,
       memD (write xs 0x98 8 Allocator.retPC) (lock f) d (Allocator.tableMem vs)⟩
      (Allocator.Sites.allocatorInit_at178.drop 10) = Q d (Allocator.tableMem vs) := by
  kernel_rfl

private theorem load {r : RegMap} {xs : Bytes} {m : Memory} {i : Site}
    {rest : List Site} {pc : Addr} (rd : Reg) (off : Nat) (npc : Addr)
    (hp : pc = i.pc) (ha : i.act = .load .ld rd 2 (BitVec.ofNat 12 off))
    (hn : i.row.npc i.pc = npc) (hs : r.get 2 = Allocator.sp)
    (hl : let a := Allocator.sp + BitVec.signExtend 64 (BitVec.ofNat 12 off)
      (rd != 0#5 && legal a 8) = true ∧
      (Span.mk (phys Allocator.sp) 0xa0 (fun _ => 0)).covers (physical a) 8 = true ∧
      (Span.mk (phys Allocator.sp) 0xa0 (fun _ => 0)).offset (physical a) = off) :
    Early.run pc ⟨r,⟨phys Allocator.sp,0xa0,xs⟩ :: m⟩ (i :: rest) =
      Early.run npc ⟨r.set rd (read xs off 8),⟨phys Allocator.sp,0xa0,xs⟩ :: m⟩ rest := by
  let a := Allocator.sp + BitVec.signExtend 64 (BitVec.ofNat 12 off)
  change (rd != 0#5 && legal a 8) = true ∧
      (Span.mk (phys Allocator.sp) 0xa0 xs).covers (physical a) 8 = true ∧
      (Span.mk (phys Allocator.sp) 0xa0 xs).offset (physical a) = off at hl
  obtain ⟨hl,hc,ho⟩ := hl
  unfold a at *
  rw [Early.run,ite_eq_left hp,ha,hn]
  simp only [Act.run,Load.run,Load.width,Load.extend,withWord_eq,applyWord_eq,hs,
    hl,ite_true,Early.access,hc,Span.set,Span.read,ho,Option.map_some,Option.bind_some]

private theorem reload (r : RegMap) (xs : Bytes) (m : Memory) (h : r.get 2 = Allocator.sp) :
    Early.run (rv_pc% KA.allocatorInit [178]) ⟨r,⟨phys Allocator.sp,0xa0,xs⟩ :: m⟩
      (Allocator.Sites.allocatorInit_at178.take 3) =
    some ((rv_pc% KA.allocatorInit [181]),⟨((r.set 10 (read xs 0 8)).set 11 (read xs 8 8)).set 12 1,
      ⟨phys Allocator.sp,0xa0,xs⟩ :: m⟩) := by
  rw [show Allocator.Sites.allocatorInit_at178.take 3 =
      [Allocator.Sites.allocatorInit_at178[0],Allocator.Sites.allocatorInit_at178[1],Allocator.Sites.allocatorInit_at178[2]] by rfl]
  refine Eq.trans (load 10 0 (rv_pc% KA.allocatorInit [179])
    (by kernel_rfl) rfl (by kernel_rfl) h (by decide +kernel)) ?_
  refine Eq.trans (load 11 8 (rv_pc% KA.allocatorInit [180])
    (by kernel_rfl) rfl (by kernel_rfl) h (by decide +kernel)) ?_
  rfl

private theorem stackFacts (xs : Bytes) (a z u w : Addr) :
    read (stack xs a z u w) 0 8 = a ∧ read (stack xs a z u w) 8 8 = z ∧
    read (stack (write xs 0x98 8 Allocator.retPC) a z u w) 0x98 8 = Allocator.retPC := by
  refine ⟨?_,?_,?_⟩
  all_goals apply Eq.trans _ (pack_eq _); kernel_rfl

def Winners.hasHigh (s : Winners) := s.u.ult s.w

def readyFor (pools : Winners) (vs : Bytes) (s : Early.State) : Prop :=
  s.regs.get 2 = Allocator.sp ∧ s.regs.get 8 = KA.allocator ∧ s.regs.get 9 = pools.u ∧
  s.regs.get 10 = pools.w ∧ s.regs.get 12 = pools.u ∧
  s.regs.get 13 = pools.z ∧ s.regs.get 14 = pools.a ∧
  s.regs.get 18 = pools.w ∧ readyMem s.mem (Allocator.tableMem vs)

def descriptorFor (pools : Winners) (ys : Bytes) :=
  KernelInit.Cpus.present ys 0
    [1,pools.a,pools.z,pools.u,pools.w,pools.a,pools.u]

theorem fields (ys : Bytes) {pools : Winners} (h : descriptorFor pools ys = true) :
    read ys 0 8 = 1 ∧ read ys 8 8 = pools.a ∧ read ys 16 8 = pools.z ∧
    read ys 24 8 = pools.u ∧ read ys 32 8 = pools.w ∧
    read ys 40 8 = pools.a ∧ read ys 48 8 = pools.u := by
  simp only [descriptorFor,KernelInit.Cpus.present,Bool.and_eq_true,checkWord_eq,and_true] at h
  exact h

def inspectFor (pools : Winners) (s : Early.State) : Option Memory :=
  match s.mem with
  | a :: f :: d :: rest =>
    if checkWord (s.regs.get 2) KernelInit.linked.second &&
       checkWord a.base (phys Allocator.sp) && a.len == 0xa0 &&
       checkWord f.base Allocator.lockPA && f.len == 4 &&
       checkWord d.base (Allocator.lockPA + 8) && d.len == 56 &&
       (List.range 4).all (fun i => f.bytes i == Publish.bytes 0 i) &&
       descriptorFor pools d.bytes
    then some rest else none
  | _ => none

private theorem selected (pools : Winners) (d : Bytes) :
    descriptorFor pools (output d pools.a pools.z pools.u pools.w) = true := by
  simp only [descriptorFor,KernelInit.Cpus.present,Bool.and_eq_true,checkWord_eq,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply Eq.trans _ (pack_eq _); kernel_rfl

private theorem project_ok {s : Early.State} {vs : Bytes} {pools : Winners}
    (h : project (fun d m => descriptorFor pools d = true ∧ m = Allocator.tableMem vs) s) :
    inspectFor pools s = some (Allocator.tableMem vs) := by
  unfold project at h
  split at h
  case h_2 => contradiction
  rename_i a f d m eq
  split at h
  case isFalse => contradiction
  rename_i ok
  rw [inspectFor,eq]
  simp only [ok,h.1,h.2,Bool.true_and,ite_true]

private theorem finishRun (r : RegMap) (xs f d vs : Bytes) (pools : Winners)
    (ha : r.get 2 = Allocator.sp) (hb : r.get 8 = KA.allocator)
    (hc : read xs 0x98 8 = Allocator.retPC) (hf : lock f = f) (hd : descriptorFor pools d = true) :
    Early.observe (rv_pc% KA.allocatorInit [188]) ⟨r,memD xs f d (Allocator.tableMem vs)⟩
      (Allocator.Sites.allocatorInit_at178.drop 10) Allocator.retPC (inspectFor pools) =
      some (Allocator.tableMem vs) := by
  have eq := restore r xs f d vs
    (fun d m => descriptorFor pools d = true ∧ m = Allocator.tableMem vs)
  rw [set_known r _ _ ha,set_known r _ _ hb, Regions.Dram.unchanged _ hc,hf] at eq
  obtain ⟨t,run,h⟩ := Conditions.sound (Eq.mpr eq ⟨hd,rfl⟩)
  rw [Early.observe,run]
  exact (ite_eq_left ((checkWord_eq ..).mpr rfl)).trans (project_ok h)

private theorem prepend {pc target pf : Addr} {s t : Early.State} {ops code : List Site}
    {check : Early.State → Option Memory} {m : Memory}
    (h : Early.run pc s ops = some (target,t))
    (k : Early.observe target t code pf check = some m) :
    Early.observe pc s (ops ++ code) pf check = some m := by
  rw [Early.observe,run_append,h]
  exact k

private theorem publish (r : RegMap) (xs f d vs : Bytes) (pools : Winners)
    (ha : r.get 2 = Allocator.sp) (hb : r.get 8 = KA.allocator)
    (hj : r.get 9 = pools.u) (hs : r.get 18 = pools.w)
    (hc : read xs 0x98 8 = Allocator.retPC) (hf : lock f = f)
    (h0 : read xs 0 8 = pools.a) (h8 : read xs 8 8 = pools.z) :
    Early.observe (rv_pc% KA.allocatorInit [178]) ⟨r,memD xs f d (Allocator.tableMem vs)⟩
      (Allocator.Sites.allocatorInit_at178.take 3 ++ ((Allocator.Sites.allocatorInit_at178.drop 3).take 7 ++
        Allocator.Sites.allocatorInit_at178.drop 10)) Allocator.retPC (inspectFor pools) =
      some (Allocator.tableMem vs) := by
  let m := Allocator.tableMem vs
  let a := pools.a
  let z := pools.z
  have hr := reload r xs
    (⟨Allocator.lockPA,4,f⟩ :: ⟨Allocator.lockPA + 8,56,d⟩ :: m) ha
  rw [h0,h8] at hr
  have hs' := storeOutput r a z pools.u pools.w xs f d m
  unfold regsD at hs'
  rw [set_known r _ _ hb,set_known r _ _ hj,set_known r _ _ hs] at hs'
  refine prepend hr (prepend hs' ?_)
  exact finishRun _ _ _ _ _ _ ha hb hc hf (selected pools d)

private theorem finish_eq (high : Bool) :
    (finish high).flatten = Allocator.Sites.allocatorInit_at102.take 4 ++
      (mid high ++ (Allocator.Sites.allocatorInit_at178.take 3 ++ ((Allocator.Sites.allocatorInit_at178.drop 3).take 7 ++
        Allocator.Sites.allocatorInit_at178.drop 10))) := by
  cases high <;> kernel_rfl

private theorem suffix (pools : Winners) (r : RegMap) (xs f d vs : Bytes)
    (hc : read xs 0x98 8 = Allocator.retPC) (hf : lock f = f) :
    Early.observe splitPC
      ⟨fixRegs r pools.a pools.z pools.u pools.w,
        memD xs f d (Allocator.tableMem vs)⟩
      (finish pools.hasHigh).flatten Allocator.retPC (inspectFor pools) =
      some (Allocator.tableMem vs) := by
  let a := pools.a
  let z := pools.z
  let i := pools.u
  let j := pools.w
  let ys := stack xs a z i j
  obtain ⟨h0,h8,_⟩ := stackFacts xs a z i j
  have hr : read ys 0x98 8 = Allocator.retPC := by
    have e := (stackFacts xs a z i j).2.2
    rw [Regions.Dram.unchanged _ hc] at e
    exact e
  have eq := skipLog pools.hasHigh r a z i j ys f d vs
  obtain ⟨⟨u,m⟩,run,lo⟩ := Conditions.sound (Eq.mpr eq ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨sp,g8,g9,g18,mem⟩ := lo
  change m = memD ys f d (Allocator.tableMem vs) at mem
  subst m
  rw [finish_eq]
  exact prepend (storeStack r a z i j xs f d _) (prepend run (publish u ys f d vs pools sp g8 g9 g18 hr hf h0 h8))

private theorem release (pools : Winners) (s : Early.State) (vs : Bytes)
    (h : readyFor pools vs s) :
    Early.observe splitPC s (finish pools.hasHigh).flatten Allocator.retPC (inspectFor pools) =
      some (Allocator.tableMem vs) := by
  obtain ⟨r,m⟩ := s
  obtain ⟨sp,h8,h9,h10,h12,h13,h14,h18,hm⟩ := h
  simp only at sp h8 h9 h10 h12 h13 h14 h18 hm
  match m with
  | ⟨a,n,xs⟩ :: ⟨b,k,f⟩ :: ⟨c,j,d⟩ :: rest =>
    simp only [readyMem] at hm
    split at hm
    case isFalse => contradiction
    rename_i ok
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,hc⟩,hf⟩ := ok
    have lockEq : lock f = f := by
      funext i
      unfold lock
      split
      · next hi => exact (hf _ hi).symm
      rfl
    have hs := suffix pools r xs f d vs hc lockEq
    dsimp only [fixRegs] at hs
    rw [set_known r _ _ sp,set_known r _ _ h8,set_known r _ _ h9,set_known r _ _ h10,
      set_known r _ _ h12,set_known r _ _ h13,set_known r _ _ h14,set_known r _ _ h18] at hs
    rw [hm]
    exact hs
  | [] | [_] | [_,_] => contradiction

/-- The real allocator body from successful lock acquisition until return.
The descriptor and both cursors are published and the lock is released.
Only the table capacity and the search bounds constrain the input rows. -/
theorem selectTable {rs : List Region} (ok : ∀ y ∈ rs, SoundRow y)
    (ne : rs ≠ []) (fits : rs.length ≤ 512) (r : RegMap) (xs d vs : Bytes) :
    let table := Allocator.seedFor rs vs
    let pools := vacant.select rs
    Early.observe Allocator.checkPC (entryState r xs d table)
      ((pre ++ trace vacant rs) ++ (finish pools.hasHigh).flatten)
      Allocator.retPC (inspectFor pools) = some (Allocator.tableMem table) := by
  obtain ⟨q,m,exec,sp,addr,live,mem⟩ := scanTable ok ne fits r xs d vs
  obtain ⟨_,_,_,_,u,w,u',z,a,_,_,w'⟩ := live
  exact prepend exec (release _ _ _ ⟨sp,addr,u,w,u',z,a,w',mem⟩)

end Selection
end M0.Runtime.Geometry
