import M0.Runtime.Geometry.Conditions
import M0.Runtime.Geometry.Bounds

/-! Symbolic execution of the two passes over the normalized region table.
Every occupied interval belonging to RAM contributes to the upper bound,
including the DTB. The leading non-RAM interval is ignored by both passes. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early
open M0.Regions.Normalize M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

namespace Scan

private def pick (pc : Addr) : Bool :=
  [0x450,0x4b4].contains (pc - KA.frameMeta).toNat

private def mv (x : Addr) := applyWord (· + ·) 0 x
private def start (x : Nat) := pack (BitVec.ofNat 64 x)
private def stop (a z : Nat) := applyWord (· + ·) (start a) (start (z - a))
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

private def choices (l : RegionLayout) (m : Memory) :=
  let a := l.ram.base
  let k := l.kernelStart
  let e := l.kernelEnd
  let d := l.dtbStart
  let z := l.dtbEnd
  let h := l.ram.limit
  let lo := mask (start a)
  let hi := mv (stop z h)
  let base := BitVec.ofNat 64 (FrameMeta.trackedBase l.ram)
  let limit := BitVec.ofNat 64 h
  bcond .BLTU (start a) (start k) = true ∧
  bcond .BLTU (start a) (start e) = true ∧
  bcond .BLTU (start a) (start d) = true ∧
  bcond .BLTU (start a) (start z) = true ∧
  bcond .BLTU (stop k e) (stop a k) = false ∧
  bcond .BLTU (stop e d) (mv (stop k e)) = false ∧
  bcond .BLTU (stop d z) (mv (stop e d)) = false ∧
  bcond .BLTU (stop z h) (mv (stop d z)) = false ∧
  hi = limit ∧ pack lo = base ∧ pack hi = limit ∧ pack lo = base ∧ m = m

private theorem checked (l : RegionLayout) (r : RegMap) (xs vs ro dt : Bytes) :
    let mem := FrameMeta.tail (Allocator.seedFor l.regions vs) ro dt
    obligations pick FrameMeta.csrPC (result l mem) KA.frameMeta
      ⟨(r.set 1 (KA.ostdInit + 0xf6)).set 2 KernelInit.linked.second, KernelInit.work xs mem⟩
        FrameMeta.program = choices l mem := by dsimp only; kernel_rfl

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
    mask (start bank.base) = BitVec.ofNat 64 (FrameMeta.trackedBase bank) := by
  rw [mask, applyWord_eq, start, pack_eq, BitVec.and_comm, roundDown]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rfl

private theorem stop_eq {x y : Nat} (h : x < y) :
    stop x y = BitVec.ofNat 64 y := by
  simp only [stop, start, applyWord_eq, pack_eq, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_lt h)]

private theorem mv_eq (x : Addr) : mv x = x := by
  rw [mv,applyWord_eq]; apply BitVec.zero_add

private theorem justified {l : RegionLayout} (v : l.Valid) (m : Memory) : choices l m := by
  have ha := v.before
  have hb := v.kernel
  have hc := v.gap
  have hd := v.blob
  have he := v.after
  have hf := v.top
  simp only [choices, mv_eq, stop_eq ha, stop_eq hb, stop_eq hc, stop_eq hd, stop_eq he,
    mask_eq l.ram (by omega)]
  simp only [start, pack_eq, bcond, and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try apply Bool.eq_false_iff.mpr
    simp only [ne_eq, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat]
    omega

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
  obtain ⟨t,run,h⟩ := Conditions.sound
    (Eq.mpr (checked (layoutFor b) r xs vs ro dt) (justified v _))
  rw [Early.observe,run]
  exact (ite_eq_left ((checkWord_eq _ _).mpr rfl)).trans (result_ok h)

end Scan

theorem Suitable.scanOK {b : BootConfig} (h : Suitable b) (hb : b.Valid)
    (positive : 0 < b.ram.base) : FrameMeta.ScanOK b (layoutFor b).regions :=
  Scan.scanOK (h.layout hb positive)

end M0.Runtime.Geometry
