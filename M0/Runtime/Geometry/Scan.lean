import M0.Runtime.Geometry.Conditions
import M0.Runtime.Geometry.Bounds
import M0.Memory.FrameMeta.Extrema.Layout

/-! Symbolic execution of the two passes over the normalized region table.
Every occupied interval belonging to RAM contributes to the upper bound,
including the DTB. The leading non-RAM interval is ignored by both passes. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early
open M0.Regions.Normalize M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

namespace Scan

open FrameMeta.Extrema

def prologue := FrameMeta.Sites.enter.take 23
def entered (s : State) := ((Early.run KA.frameMeta s prologue).getD (0,s)).2

/-- A stack prefix can be split differently by each caller. It suffices
to have access to the same table bytes after the prologue. -/
def TableAt (vs : Bytes) (m : Memory) : Prop :=
  ∀ (a : PAddr) (n off : Nat), a.toNat = (KA.highPA KA.earlyInfo).toNat + off → off+n ≤ 0x3040 →
    Report.Word m a n (read vs off n)

theorem TableAt.head {vs : Bytes} {rest : Memory} {len : Nat} (enough : 0x3040 ≤ len) :
    TableAt vs (⟨KA.highPA KA.earlyInfo,len,vs⟩ :: rest) := by
  intro a n off addr bound
  have hit : (Span.mk (KA.highPA KA.earlyInfo) len vs).covers a n = true := by
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]; omega
  rw [Report.Word,Early.access,ite_eq_left hit]
  simp only [Span.read,Span.set,Span.offset,addr,Nat.add_sub_cancel_left]

theorem TableAt.push {vs : Bytes} {rest : Memory} {base : PAddr} {len : Nat} {xs : Bytes}
    (below : base.toNat + len < (KA.highPA KA.earlyInfo).toNat) (table : TableAt vs rest) :
    TableAt vs (⟨base,len,xs⟩ :: rest) := by
  intro a n off addr bound
  have miss : ¬ (Span.mk base len xs).covers a n = true := by
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq]; omega
  have h := table a n off addr bound
  rw [Report.Word] at h ⊢
  rw [Early.access,ite_eq_right miss,h]; rfl

private def atOffset (vs : Bytes) (i : Nat) : Region :=
  ⟨read vs (0x38 + 24 * i) 8,read vs (0x40 + 24 * i) 8,read vs (0x48 + 24 * i) 1⟩

private theorem projection (l : RegionLayout) (vs : Bytes) :
    (List.range' 0 6).map (atOffset (Allocator.seedFor l.regions vs)) = l.regions := by
  have raw : (List.range' 0 6).map (atOffset (Allocator.seedFor l.regions vs)) =
      l.regions.map (fun x => Region.mk (pack x.start) (pack x.size) x.tag) := by kernel_rfl
  have eq : (fun x : Region => Region.mk (pack x.start) (pack x.size) x.tag) = id := by
    funext x; simp [pack_eq]
  rw [raw,eq,List.map_id]

private def covers (p : PAddr) (n off : Nat) :=
  Early.legal p n = true ∧ (physical p).toNat = (KA.highPA KA.earlyInfo).toNat + off ∧
    off+n ≤ 0x3040

private theorem slots : ∀ i : Fin 512,
    covers (cursor i.val) 1 (0x48 + 24 * i.val) ∧
    covers (cursor i.val - 16) 8 (0x38 + 24 * i.val) ∧
    covers (cursor i.val - 8) 8 (0x40 + 24 * i.val) := by
  unfold covers
  decide +kernel

private theorem readRows {m : Memory} {vs : Bytes} (h : TableAt vs m)
    (i n : Nat) (fits : i+n ≤ 512) :
    Rows bootMachine.ram m (cursor i) ((List.range' i n).map (atOffset vs)) := by
  have get {p : PAddr} {k off : Nat} (ok : covers p k off) :
      Field bootMachine.ram m p k (read vs off k) := ⟨ok.1,h _ _ _ ok.2.1 ok.2.2⟩
  induction n generalizing i with
  | zero => exact True.intro
  | succ n ih =>
    have ok := slots ⟨i,by omega⟩
    rw [List.range'_succ,List.map_cons]
    refine ⟨⟨get ok.1,get ok.2.1,get ok.2.2⟩,?_⟩
    rw [← cursor_succ]
    exact ih _ (by omega)

/-- Concrete memory layouts only have to supply the prologue, count
and row loads. The comparisons and cursor arithmetic are shared. -/
structure Input (l : RegionLayout) (vs : Bytes) (s : State) : Prop where
  setup : Early.run KA.frameMeta s prologue = some (guardPC,entered s)
  stack : (entered s).regs.get 2 = FrameMeta.metaSP
  base : (entered s).regs.get 8 = KA.earlyInfo
  size : (entered s).regs.get 11 = BitVec.ofNat 64 l.regions.length
  table : TableAt (Allocator.seedFor l.regions vs) (entered s).mem

def resume (l : RegionLayout) (s : State) (q : RegMap) : State :=
  ⟨(((q.set 2 FrameMeta.metaSP).set 3 (s.regs.get 3)).set 10
    (BitVec.ofNat 64 l.ram.base)).set 18 (BitVec.ofNat 64 l.ram.limit),(entered s).mem⟩

def logging := FrameMeta.Sites.report ++ (FrameMeta.Sites.dispatch ++ FrameMeta.Sites.fallback)

def check (l : RegionLayout) (s : State) (post : State → Prop) (q : RegMap) :=
  obligations (fun _ => false) FrameMeta.csrPC post Pass.high.finish (resume l s q) logging

private theorem schedule (l : RegionLayout) :
    FrameMeta.program = prologue ++ ((guardSites ++ bootPath l) ++ logging) := by kernel_rfl

private def mask (x : Addr) := applyWord (· &&& ·) 0xfffffffffffc0000 x

private def result (l : RegionLayout) (m : Memory) (s : Early.State) : Prop :=
  match s.mem with
  | x :: rest =>
    if checkWord x.base KernelInit.floor && x.len == 0x30d0 &&
       checkWord (s.regs.get 1) FrameMeta.resumePC && checkWord (s.regs.get 2) FrameMeta.logSP &&
       checkWord (s.regs.get 8) KA.serialPort && checkWord (s.regs.get 10) 2 &&
       checkWord (read x.bytes 0x2f68 8) FrameMeta.resumePC &&
       checkWord (read x.bytes 0x30c8 8) (KA.ostdInit + 0xf6) && FrameMeta.formatRecord x.bytes
    then s.regs.get 18 = BitVec.ofNat 64 l.ram.limit ∧
      read x.bytes 0x2f70 8 = BitVec.ofNat 64 (FrameMeta.trackedBase l.ram) ∧ read x.bytes 0x2f78 8 = BitVec.ofNat 64 l.ram.limit ∧
      read x.bytes 0x2f80 8 = BitVec.ofNat 64 (FrameMeta.trackedBase l.ram) ∧ rest = m
    else False
  | _ => False

def choices (l : RegionLayout) (m : Memory) :=
  let lo := mask (BitVec.ofNat 64 l.ram.base)
  let base := BitVec.ofNat 64 (FrameMeta.trackedBase l.ram)
  let hi := BitVec.ofNat 64 l.ram.limit
  hi = hi ∧ pack lo = base ∧ pack hi = hi ∧ pack lo = base ∧ m = m

private def input (l : RegionLayout) (r : RegMap) (xs vs ro dt : Bytes) : State :=
  ⟨(r.set 1 (KA.ostdInit + 0xf6)).set 2 KernelInit.linked.second,
   KernelInit.work xs (FrameMeta.tail (Allocator.seedFor l.regions vs) ro dt)⟩

private theorem load (l : RegionLayout) (r : RegMap) (xs vs ro dt : Bytes) :
    Input l vs (input l r xs vs ro dt) := by
  refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  let u := (entered (input l r xs vs ro dt)).mem
  have shape : u = KernelInit.work (u[0]?.map Span.bytes |>.getD xs)
      (FrameMeta.tail (Allocator.seedFor l.regions vs) ro dt) := by unfold u; kernel_rfl
  change TableAt _ u
  rw [shape]
  exact TableAt.push (by decide +kernel) (TableAt.head (by decide +kernel))

private theorem checked (l : RegionLayout) (r q : RegMap) (xs vs ro dt : Bytes) :
    let mem := FrameMeta.tail (Allocator.seedFor l.regions vs) ro dt
    check l (input l r xs vs ro dt) (result l mem) q = choices l mem := by
  dsimp only
  kernel_rfl

private theorem roundDown (x : Addr) :
    x &&& (0xfffffffffffc0000 : Addr) = (x >>> 18) <<< 18 := by
  rw [show (0xfffffffffffc0000 : Addr) = BitVec.allOnes 64 <<< 18 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  by_cases h : i < 18
  · simp [h]
  · simp [h,hi,show i - 18 < 64 by omega, show 18 + (i-18) = i by omega]

private theorem mask_eq (bank : RamBank) (h : bank.base < 2^64) :
    mask (BitVec.ofNat 64 bank.base) = BitVec.ofNat 64 (FrameMeta.trackedBase bank) := by
  rw [mask, applyWord_eq, BitVec.and_comm, roundDown]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rfl

theorem justified {l : RegionLayout} (v : l.Valid) (m : Memory) : choices l m := by
  have le := (layoutBounds v).nonempty
  have lt := (layoutBounds v).fits
  simp [choices,pack_eq,mask_eq l.ram (by omega)]

theorem execute {l : RegionLayout} {s : State} {post : State → Prop}
    {vs : Bytes} {mem : Memory} (v : l.Valid) (data : Input l vs s) (done : ∀ q, check l s post q = choices l mem) :
    ∃ t, Early.run KA.frameMeta s FrameMeta.program = some (FrameMeta.csrPC,t) ∧ post t := by
  have rows : Rows bootMachine.ram (entered s).mem (cursor 0)
      ((List.range' 0 6).map (atOffset (Allocator.seedFor l.regions vs))) := readRows data.table 0 6 (by decide)
  rw [projection] at rows
  obtain ⟨q,lo,hi,body⟩ := bootScan v data.base data.size rows
  have sp : q.get 2 = FrameMeta.metaSP :=
    (run_preserves (k := 2) (by change keeps 2 (guardSites ++ bootPath l) = true; kernel_rfl)
      body).trans data.stack
  have gp : q.get 3 = s.regs.get 3 :=
    run_preserves (k := 3) (by kernel_rfl) (run_chain data.setup body)
  obtain ⟨t,final,out⟩ := Conditions.sound ((done q).mpr (justified v mem))
  rw [resume,set_known _ _ _ sp,set_known _ _ _ gp,set_known _ _ _ lo,set_known _ _ _ hi] at final
  rw [schedule l]
  exact ⟨t,run_chain data.setup (run_chain body final),out⟩

private theorem result_ok {b : BootConfig} {m : Memory} {s : Early.State}
    (h : result (layoutFor b) m s) :
    KernelInit.observeFrame (FrameMeta.checkFor b) s = some m := by
  unfold result at h
  split at h
  case h_2 => contradiction
  rename_i x rest eq
  split at h
  case isFalse => contradiction
  rename_i ok
  obtain ⟨hi,lo,hi',lo',rfl⟩ := h
  change s.regs.get 18 = b.limit at hi
  change read x.bytes 0x2f70 8 = FrameMeta.trackedStart b at lo
  change read x.bytes 0x2f78 8 = b.limit at hi'
  change read x.bytes 0x2f80 8 = FrameMeta.trackedStart b at lo'
  rw [KernelInit.observeFrame,eq]
  simp only [Bool.and_eq_true, checkWord_eq, _root_.and_assoc] at ok
  obtain ⟨ha,hn,h1,h2,h8,h10,h68,hc8,hf⟩ := ok
  simp only [FrameMeta.checkFor, Bool.and_eq_true, checkWord_eq, ha,hn,h1,h2,h8,h10,
    h68,hc8,hf,hi,lo,hi',lo',and_self,ite_true]

theorem scanOK {b : BootConfig} (v : (layoutFor b).Valid) :
    FrameMeta.ScanOK b (layoutFor b).regions := by
  intro r xs vs ro dt
  obtain ⟨t,run,h⟩ := execute (post := result (layoutFor b)
      (FrameMeta.tail (Allocator.seedFor (layoutFor b).regions vs) ro dt))
    (mem := FrameMeta.tail (Allocator.seedFor (layoutFor b).regions vs) ro dt)
    v (load (layoutFor b) r xs vs ro dt) (fun q => checked (layoutFor b) r q xs vs ro dt)
  unfold input at run
  rw [Early.observe,run]
  exact (ite_eq_left ((checkWord_eq _ _).mpr rfl)).trans (result_ok h)

end Scan

theorem Suitable.scanOK {b : BootConfig} (h : Suitable b) (hb : b.Valid)
    (positive : 0 < b.ram.base) : FrameMeta.ScanOK b (layoutFor b).regions :=
  Scan.scanOK (h.layout hb positive)

end M0.Runtime.Geometry

namespace M0.FrameMeta
open M0.Regions.Normalize

theorem linkedScan : ScanOK bootConfig expected :=
  Runtime.Geometry.Scan.scanOK linked_valid

end M0.FrameMeta
