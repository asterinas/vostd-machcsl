import M0.Runtime.Geometry.Conditions
import M0.Runtime.Geometry.Bounds

/-! Discharge the linked allocator's 156-instruction selection path.
This trace scans the low 4 GiB only. The first usable run is superseded
by the middle run and the final comparison keeps that choice on a tie. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early
open M0.Regions.Normalize M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Selection

private def pick (pc : Addr) : Bool :=
  [0xc4,0xca,0xd0,0xe6,0xf6].contains (pc - KA.allocatorInit).toNat

private def mv (x : Addr) := applyWord (· + ·) 0 x
private def upper (x : Addr) := withWord x (fun y => y >>> 32)
private def start (x : Region) := pack x.start
private def stop (x : Region) := applyWord (· + ·) (pack x.size) (start x)

private def best (a z : Addr) : Addr :=
  let len := applyWord (· - ·) z a
  let borrow := if z.ult len then (1 : Addr) else 0
  let mask := applyWord (· + ·) borrow 0xffffffffffffffff
  applyWord (· &&& ·) mask len

private def low (l : RegionLayout) := span l.ram.base l.kernelStart 8
private def high (l : RegionLayout) := span l.dtbEnd l.ram.limit 8

private def round (x : Region) (a z : Addr) (keep : Bool) (rest : Prop) : Prop :=
  bcond .BNE (upper (start x)) 0 = false ∧
  bcond .BLTU (stop x) 0x100000000 = true ∧
  bcond .BGEU (start x) (stop x) = false ∧
  bcond .BGEU (best a z) (applyWord (· - ·) (mv (stop x)) (start x)) = keep ∧
  bcond .BEQ (upper (stop x)) 0 = true ∧ rest

private def readyMem (m rest : Memory) : Prop :=
  match m with
  | a :: f :: d :: tail =>
    if checkWord a.base (phys Allocator.sp) && a.len == 0xa0 &&
       checkWord f.base Allocator.lockPA && f.len == 4 &&
       checkWord d.base (Allocator.lockPA + 8) && d.len == 56 &&
       checkWord (read a.bytes 0x98 8) Allocator.retPC &&
       (List.range 4).all (fun i => f.bytes i == Publish.bytes 1 i)
    then tail = rest else False
  | _ => False

private def ready (s : Early.State) (vs : Bytes) (a z : Addr) : Prop :=
  s.regs.get 2 = Allocator.sp ∧ s.regs.get 8 = KA.allocator ∧ s.regs.get 9 = 0 ∧
  s.regs.get 10 = 0 ∧ s.regs.get 12 = 0 ∧ s.regs.get 13 = z ∧ s.regs.get 14 = a ∧
  s.regs.get 18 = 0 ∧ readyMem s.mem (Allocator.tableMem vs)

private def choices (l : RegionLayout) (m : Memory) :=
  round (low l) 0 0 false <|
  round l.main (mv (start (low l))) (mv (mv (stop (low l)))) false <|
  round (high l) (mv (start l.main)) (mv (mv (stop l.main))) true <|
  Allocator.sp = Allocator.sp ∧ KA.allocator = KA.allocator ∧ (0 : Addr) = 0 ∧
    (0 : Addr) = 0 ∧ (0 : Addr) = 0 ∧
    mv (mv (stop l.main)) = BitVec.ofNat 64 l.dtbStart ∧
    mv (start l.main) = l.main.start ∧ (0 : Addr) = 0 ∧ m = m

private def splitPC := KA.allocatorInit + 0x12a

private theorem checked (l : RegionLayout) (r : RegMap) (xs vs : Bytes) :
    let table := Allocator.seedFor l.regions vs
    obligations pick splitPC
      (fun t => ready t table l.main.start (BitVec.ofNat 64 l.dtbStart)) Allocator.checkPC
       ⟨Allocator.acquired r, Allocator.work (Allocator.stored r xs) table⟩
         (Allocator.program.take 127) =
      choices l (Allocator.tableMem table) := by dsimp only; kernel_rfl

private theorem highZero (x : Addr) (h : x.toNat < 2^32) : upper x = 0 := by
  rw [upper, withWord_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem best_eq (a z : Addr) (h : a.toNat ≤ z.toNat) : best a z = z - a := by
  have hsub := BitVec.toNat_sub_of_le (x := z) (y := a) h
  have n : ¬ z.ult (z - a) = true := by rw [BitVec.ult_iff_toNat_lt, hsub]; omega
  simp only [best, applyWord_eq, ite_eq_right n]
  exact BitVec.allOnes_and

private theorem test (x : Region) (a z : Addr) (keep : Bool) (rest : Prop)
    (ha : a.toNat ≤ z.toNat) (hx : x.start.toNat < x.stop) (top : x.stop < 2^32)
    (hk : (x.size.toNat ≤ z.toNat - a.toNat) ↔ keep = true) (hr : rest) :
    round x a z keep rest := by
  have bound : x.start.toNat < 2^32 := Nat.lt_trans hx top
  have hs : (stop x).toNat = x.stop := by
    rw [stop, start, applyWord_eq, pack_eq, pack_eq, BitVec.toNat_add]
    unfold Region.stop at *
    omega
  have hs0 := highZero (stop x) (by omega)
  have ha0 := highZero x.start bound
  have hle : x.start ≤ stop x := by
    change x.start.toNat ≤ (stop x).toNat
    omega
  have hm : mv (stop x) = stop x := by rw [mv,applyWord_eq]; apply BitVec.zero_add
  simp only [round,start,pack_eq,ha0,hs0,hm,applyWord_eq,best_eq a z ha]
  refine ⟨by decide,?_,?_,?_,by decide,hr⟩
  · rw [bcond, BitVec.ult_iff_toNat_lt,hs]; exact top
  · rw [bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt,hs]
    exact hx
  · rw [bcond]
    have d : ((stop x) - x.start).toNat = x.size.toNat := by
      rw [BitVec.toNat_sub_of_le hle,hs, Region.stop]
      omega
    cases keep <;> simp only [Bool.not_eq_false', Bool.not_eq_true', Bool.false_eq_true,
      iff_false, iff_true] at hk ⊢
    · rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_sub_of_le (show a ≤ z from ha),d]
      omega
    · apply Bool.eq_false_iff.mpr
      rw [ne_eq,BitVec.ult_iff_toNat_lt, BitVec.toNat_sub_of_le (show a ≤ z from ha),d]
      omega

private theorem stop_eq (x : Region) (h : x.stop < 2^64) : (stop x).toNat = x.stop := by
  rw [stop, start, applyWord_eq, pack_eq, pack_eq, BitVec.toNat_add]
  unfold Region.stop at *
  omega

private theorem mv_eq (x : Addr) : mv x = x := by
  rw [mv,applyWord_eq]; apply BitVec.zero_add

private theorem justified {l : RegionLayout} (v : l.Valid) (p : Prefer l)
    (top : l.ram.limit < 2^32) (m : Memory) : choices l m := by
  have ht := v.top
  have ha := v.before
  have hb := v.kernel
  have hc := v.gap
  have hd := v.blob
  have he := v.after
  have ha' : (low l).start.toNat = l.ram.base ∧
      (low l).size.toNat = l.kernelStart - l.ram.base ∧ (low l).stop = l.kernelStart :=
    span_eq ha (by omega) _
  have he' : (high l).start.toNat = l.dtbEnd ∧
      (high l).size.toNat = l.ram.limit - l.dtbEnd ∧ (high l).stop = l.ram.limit :=
    span_eq he ht _
  have hm := v.mainSize
  have hs := stop_eq (low l) (by omega)
  have hz := stop_eq l.main (by omega)
  have pm := p.1
  have pe := p.2
  simp only [choices, mv_eq,start,pack_eq]
  refine test _ _ _ _ _ (Nat.le_refl _) (by omega) (by omega) ?_ ?_
  · simp only [Bool.false_eq_true, iff_false]; omega
  refine test _ _ _ _ _ (by omega) (by omega) (by omega) ?_ ?_
  · simp only [Bool.false_eq_true, iff_false]; omega
  refine test _ _ _ _ _ (by omega) (by omega) (by omega) ?_ ?_
  · simp only [iff_true]; omega
  have e : stop l.main = BitVec.ofNat 64 l.dtbStart :=
    BitVec.eq_of_toNat_eq (by rw [hz,hm.2.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  simp only [e, and_self]

private def fixRegs (r : RegMap) (a z : Addr) :=
  let t := (((r.set 2 Allocator.sp).set 8 KA.allocator).set 9 0).set 10 0
  (((t.set 12 0).set 13 z).set 14 a).set 18 0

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

private def stack (xs : Bytes) (a z : Addr) :=
  let sp := write (write xs 0 8 a) 8 8 z
  write (write sp 16 8 0) 24 8 0

private def output (d : Bytes) (a z : Addr) :=
  let d := write (write (write d 0 8 1) 8 8 a) 16 8 z
  let d := write (write d 24 8 0) 32 8 0
  write (write d 40 8 a) 48 8 0


private def regsD (r : RegMap) (a z : Addr) :=
  ((((((r.set 8 KA.allocator).set 9 0).set 18 0).set 10 a).set 11 z).set 12 1)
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

private theorem storeOutput (r : RegMap) (a z : Addr) (xs f d : Bytes) (m : Memory) :
    Early.run (KA.allocatorInit + 0x208) ⟨regsD r a z, memD xs f d m⟩
      ((Allocator.Sites.b17.drop 3).take 7) =
      some (KA.allocatorInit + 0x218, ⟨regsD r a z,memD xs f (output d a z) m⟩) := by
  rw [show ((Allocator.Sites.b17.drop 3).take 7) =
      [Allocator.Sites.b17[3],Allocator.Sites.b17[4],Allocator.Sites.b17[5],
       Allocator.Sites.b17[6],Allocator.Sites.b17[7],Allocator.Sites.b17[8],
       Allocator.Sites.b17[9]] by rfl]
  refine Eq.trans (store 12 0 (KA.allocatorInit + 0x20a) 1
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 10 8 (KA.allocatorInit + 0x20c) a
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 11 16 (KA.allocatorInit + 0x20e) z
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 9 24 (KA.allocatorInit + 0x210) 0
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 18 32 (KA.allocatorInit + 0x214) 0
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 10 40 (KA.allocatorInit + 0x216) a
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  refine Eq.trans (store 9 48 (KA.allocatorInit + 0x218) 0
    (by kernel_rfl) rfl (by kernel_rfl) rfl rfl (by decide +kernel) (by decide +kernel)) ?_
  rfl

private theorem storeStack (r : RegMap) (a z : Addr) (xs f d : Bytes) (m : Memory) :
    Early.run splitPC ⟨fixRegs r a z, memD xs f d m⟩ (Allocator.Sites.b14.take 4) =
      some (KA.allocatorInit + 0x132, ⟨fixRegs r a z,memD (stack xs a z) f d m⟩) := by
  rw [show Allocator.Sites.b14.take 4 =
      [Allocator.Sites.b14[0],Allocator.Sites.b14[1],Allocator.Sites.b14[2],
       Allocator.Sites.b14[3]] by rfl]
  unfold memD
  refine Eq.trans (run_store .sd 2 14 0 (Allocator.sp + 0)
    (KA.allocatorInit + 0x12c) 0 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  refine Eq.trans (run_store .sd 2 13 8 (Allocator.sp + 8)
    (KA.allocatorInit + 0x12e) 8 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  refine Eq.trans (run_store .sd 2 12 16 (Allocator.sp + 16)
    (KA.allocatorInit + 0x130) 16 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  refine Eq.trans (run_store .sd 2 10 24 (Allocator.sp + 24)
    (KA.allocatorInit + 0x132) 24 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by kernel_rfl)) ?_
  rfl

private def midPC := KA.allocatorInit + 0x132
private def mid := (Allocator.program.drop 131).take 6
private def loaded (s : Early.State) (m : Memory) : Prop :=
  s.regs.get 2 = Allocator.sp ∧ s.regs.get 8 = KA.allocator ∧ s.regs.get 9 = 0 ∧
  s.regs.get 18 = 0 ∧ s.mem = m

private theorem skipLog (r : RegMap) (a z : Addr) (xs f d vs : Bytes) :
    let m := memD xs f d (Allocator.tableMem vs)
    obligations (fun _ => false) (KA.allocatorInit + 0x202)
      (fun s => loaded s m) midPC ⟨fixRegs r a z,m⟩ mid =
      (Allocator.sp = Allocator.sp ∧ KA.allocator = KA.allocator ∧ (0:Addr) = 0 ∧ (0:Addr) = 0 ∧ m = m) := by
  dsimp only
  kernel_rfl

private theorem restore (r : RegMap) (xs f d vs : Bytes) (Q : Bytes → Memory → Prop) :
    obligations (fun _ => false) Allocator.retPC (project Q) (KA.allocatorInit + 0x218)
      ⟨(r.set 2 Allocator.sp).set 8 KA.allocator,
       memD (write xs 0x98 8 Allocator.retPC) (lock f) d (Allocator.tableMem vs)⟩
      (Allocator.Sites.b17.drop 10) = Q d (Allocator.tableMem vs) := by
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
    Early.run (KA.allocatorInit + 0x202) ⟨r,⟨phys Allocator.sp,0xa0,xs⟩ :: m⟩
      (Allocator.Sites.b17.take 3) =
    some (KA.allocatorInit + 0x208,⟨((r.set 10 (read xs 0 8)).set 11 (read xs 8 8)).set 12 1,
      ⟨phys Allocator.sp,0xa0,xs⟩ :: m⟩) := by
  rw [show Allocator.Sites.b17.take 3 =
      [Allocator.Sites.b17[0],Allocator.Sites.b17[1],Allocator.Sites.b17[2]] by rfl]
  refine Eq.trans (load 10 0 (KA.allocatorInit + 0x204)
    (by kernel_rfl) rfl (by kernel_rfl) h (by decide +kernel)) ?_
  refine Eq.trans (load 11 8 (KA.allocatorInit + 0x206)
    (by kernel_rfl) rfl (by kernel_rfl) h (by decide +kernel)) ?_
  rfl

private theorem stackFacts (xs : Bytes) (a z : Addr) :
    read (stack xs a z) 0 8 = a ∧ read (stack xs a z) 8 8 = z ∧
    read (stack (write xs 0x98 8 Allocator.retPC) a z) 0x98 8 = Allocator.retPC := by
  refine ⟨?_,?_,?_⟩
  all_goals apply Eq.trans _ (pack_eq _); kernel_rfl

private theorem selected (l : RegionLayout) (d : Bytes) :
    Allocator.selected (output d l.main.start (BitVec.ofNat 64 l.dtbStart)) l = true := by
  simp only [Allocator.selected,KernelInit.Cpus.present,Bool.and_eq_true,checkWord_eq,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply Eq.trans _ (pack_eq _); kernel_rfl

private theorem project_ok {s : Early.State} {vs : Bytes} {l : RegionLayout}
    (h : project (fun d m => Allocator.selected d l = true ∧ m = Allocator.tableMem vs) s) :
    Allocator.inspect l s = some (Allocator.tableMem vs) := by
  unfold project at h
  split at h
  case h_2 => contradiction
  rename_i a f d m eq
  split at h
  case isFalse => contradiction
  rename_i ok
  rw [Allocator.inspect,eq]
  simp only [ok,h.1,h.2,Bool.true_and,ite_true]

private theorem finishRun (r : RegMap) (xs f d vs : Bytes) (l : RegionLayout)
    (ha : r.get 2 = Allocator.sp) (hb : r.get 8 = KA.allocator)
    (hc : read xs 0x98 8 = Allocator.retPC) (hf : lock f = f) (hd : Allocator.selected d l = true) :
    Early.observe (KA.allocatorInit + 0x218) ⟨r,memD xs f d (Allocator.tableMem vs)⟩
      (Allocator.Sites.b17.drop 10) Allocator.retPC (Allocator.inspect l) =
      some (Allocator.tableMem vs) := by
  have eq := restore r xs f d vs
    (fun d m => Allocator.selected d l = true ∧ m = Allocator.tableMem vs)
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

private theorem publish (r : RegMap) (xs f d vs : Bytes) (l : RegionLayout)
    (ha : r.get 2 = Allocator.sp) (hb : r.get 8 = KA.allocator)
    (hj : r.get 9 = 0) (hs : r.get 18 = 0)
    (hc : read xs 0x98 8 = Allocator.retPC) (hf : lock f = f)
    (h0 : read xs 0 8 = l.main.start) (h8 : read xs 8 8 = BitVec.ofNat 64 l.dtbStart) :
    Early.observe (KA.allocatorInit + 0x202) ⟨r,memD xs f d (Allocator.tableMem vs)⟩
      (Allocator.Sites.b17.take 3 ++ ((Allocator.Sites.b17.drop 3).take 7 ++
        Allocator.Sites.b17.drop 10)) Allocator.retPC (Allocator.inspect l) =
      some (Allocator.tableMem vs) := by
  let m := Allocator.tableMem vs
  let a := l.main.start
  let z := BitVec.ofNat 64 l.dtbStart
  have hr := reload r xs
    (⟨Allocator.lockPA,4,f⟩ :: ⟨Allocator.lockPA + 8,56,d⟩ :: m) ha
  rw [h0,h8] at hr
  have hs' := storeOutput r a z xs f d m
  unfold regsD at hs'
  rw [set_known r _ _ hb,set_known r _ _ hj,set_known r _ _ hs] at hs'
  refine prepend hr (prepend hs' ?_)
  exact finishRun _ _ _ _ _ _ ha hb hc hf (selected l d)

private theorem suffix (l : RegionLayout) (r : RegMap) (xs f d vs : Bytes)
    (hc : read xs 0x98 8 = Allocator.retPC) (hf : lock f = f) :
    Early.observe splitPC
      ⟨fixRegs r l.main.start (BitVec.ofNat 64 l.dtbStart), memD xs f d (Allocator.tableMem vs)⟩
      (Allocator.program.drop 127) Allocator.retPC (Allocator.inspect l) =
      some (Allocator.tableMem vs) := by
  let a := l.main.start
  let z := BitVec.ofNat 64 l.dtbStart
  let ys := stack xs a z
  obtain ⟨h0,h8,_⟩ := stackFacts xs a z
  have hr : read ys 0x98 8 = Allocator.retPC := by
    have e := (stackFacts xs a z).2.2
    rw [Regions.Dram.unchanged _ hc] at e
    exact e
  have eq := skipLog r a z ys f d vs
  obtain ⟨⟨u,m⟩,run,lo⟩ := Conditions.sound (Eq.mpr eq ⟨rfl,rfl,rfl,rfl,rfl⟩)
  obtain ⟨sp,g8,g9,g18,mem⟩ := lo
  change m = memD ys f d (Allocator.tableMem vs) at mem
  subst m
  rw [show Allocator.program.drop 127 = Allocator.Sites.b14.take 4 ++
    (mid ++ (Allocator.Sites.b17.take 3 ++ ((Allocator.Sites.b17.drop 3).take 7 ++
      Allocator.Sites.b17.drop 10))) by kernel_rfl]
  exact prepend (storeStack r a z xs f d _) (prepend run (publish u ys f d vs l sp g8 g9 g18 hr hf h0 h8))

private theorem release (l : RegionLayout) (s : Early.State) (vs : Bytes)
    (h : ready s vs l.main.start (BitVec.ofNat 64 l.dtbStart)) :
    Early.observe splitPC s (Allocator.program.drop 127) Allocator.retPC (Allocator.inspect l) =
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
    have hs := suffix l r xs f d vs hc lockEq
    dsimp only [fixRegs] at hs
    rw [set_known r _ _ sp,set_known r _ _ h8,set_known r _ _ h9,set_known r _ _ h10,
      set_known r _ _ h12,set_known r _ _ h13,set_known r _ _ h14,set_known r _ _ h18] at hs
    rw [hm]
    exact hs
  | [] | [_] | [_,_] => contradiction

theorem selectOK {l : RegionLayout} (v : l.Valid) (prefer : Prefer l) (top : l.ram.limit < 2^32) :
    Allocator.SelectOK l := by
  intro r xs vs
  obtain ⟨t,run,outputs⟩ := Conditions.sound (Eq.mpr (checked l r xs vs) (justified v prefer top _))
  rw [← List.take_append_drop 127 Allocator.program]
  exact prepend run (release l t _ outputs)

end Selection

theorem Suitable.selectOK {b : BootConfig} (h : Suitable b) (hb : b.Valid)
    (positive : 0 < b.ram.base) (top : b.ram.limit < 2^32) :
    Allocator.SelectOK (layoutFor b) :=
  Selection.selectOK (h.layout hb positive) h.prefer top

end M0.Runtime.Geometry
