import M0.Runtime.Kspace.Table.Boot.KernelOnce.Spec
import M0.Runtime.Metadata.Spills
import M0.Code.Project

/-! The LR/SC loop can retry with arbitrary scratch registers. Only the
success branch changes the flag from zero to one. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {d : Nat} {va pa ra value : PAddr}

theorem Room.area (h : Room d) : Slots.Area (d-64) 24 40 slots :=
  Slots.area _ _ _ _ (by have := h.align; omega)
    (by have := h.upper; have := h.lower; omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem Room.endAt (h : Room d) : (bottom d).toNat + 40 = initStackPA.toNat + d := by
  have start := h.area.start
  have low := h.lower
  unfold bottom
  omega

def spills (d : Nat) (r : RegMap) := assignments (r.set 2 (frame d)) slots

def prepared (s : State) (d : Nat) (va : PAddr) : State :=
  let r := ((s.regs.set 2 (frame d)).set 12 255).set 13 (va+8)
  ⟨r.set 14 1,install s.mem (spills d s.regs)⟩

private def setup := rv_sites% KA.tableOnceSnapshot [rv_pc% KA.kernelTableSlow [6],acquirePC]
private def setupPC := rv_pc% KA.kernelTableSlow [6]
private def setupOps : List Instruction := rv_ops% setup
private def ops : List Instruction :=
  ⟨KA.kernelTableSlow,KA.kernelTableSlow+2,.core (.simple (.addi 2 2 (-64)))⟩ ::
    (storeOps (KA.kernelTableSlow+2) slots ++ setupOps)

theorem prepare (h : Ready s d va pa value ra) :
    Early.run KA.kernelTableSlow s save imageBank = some (acquirePC,prepared s d va) := by
  have cells := StackStores.ready (spills d s.regs) h.space h.room.area.ready
  have ptr : s.regs.get 2 + (-64) = frame d := by
    rw [h.stack]
    exact Stack.minus h.room.lower
  apply Instruction.link (ops := ops) (by kernel_rfl)
  unfold ops
  unfold spills at cells
  erw [PadIntegral.adjust (k := -64) (frame d) (by exact ptr),Borrow.push cells]
  rw [show KA.kernelTableSlow + 2 + BitVec.ofNat 64 (slots.length * 2) = setupPC by kernel_rfl]
  unfold setupOps
  erw [PadIntegral.literal 255,Steps.addi (va+8) (by exact congrArg (·+8) h.arg),
    PadIntegral.literal 1]
  rfl

theorem pushed (h : Ready s d va pa value ra) :
    Writes s.mem (prepared s d va).mem (bottom d) 40 :=
  StackStores.footprint _ (spills d s.regs) _ _ h.room.area.bounds

def exchange (loc : Location va pa) : CAS where
  start := acquirePC
  lr := atom[0].2
  middle := (atom.drop 1).take 5
  store := rv_pc% KA.kernelTableSlow [15]
  sc := atom[6].2
  back := atom[7].2
  src := 13
  old := 15
  tmp := 16
  off := -28
  va := va+8
  pa := pa+8
  valigned := loc.av
  paligned := loc.ap

theorem compare (loc : Location va pa) (r : RegMap) :
    (exchange loc).compareOK (((r.set 12 255).set 13 (va+8)).set 14 1) 0 1 := by
  intro x y
  let q := ((r.set 12 255).set 13 (va+8)).set 14 1
  let a := ((q.set 15 x).set 16 y).set 15 0
  let e := exchange loc
  have h : Mapped.run (e.lr.npc e.start) ⟨a,[]⟩ e.middle =
      some (e.store,⟨(((a.set 16 0).set 16 1).set 16 1).set 16 1,[]⟩) := by rfl
  simp only [RegMap.set_set_same] at h
  have eq : a.set 16 1 = (q.set 15 0).set 16 1 := by
    unfold a
    rw [RegMap.set_comm _ 16 15 _ _ (by decide),RegMap.set_set_same,RegMap.set_set_same]
  rw [eq] at h
  exact h

def acquired (s : State) (d : Nat) (va pa : PAddr) : State :=
  let u := prepared s d va
  ⟨(u.regs.set 15 0).set 16 0,put (pa+8) 4 1 u.mem⟩

theorem acquire [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Mapped.Access cpu cfg K) (h : Ready s d va pa value ra) :
    Binary.path phys K cpu cfg acquirePC ((prepared s d va).own cpu)
      atom publishPC ((acquired s d va pa).own cpu) := by
  have w := (pushed h).keep h.zero (.inl (by
    rw [h.room.endAt,h.cells.offset]
    have := h.room.upper
    have := h.cells.above
    omega))
  have load := access.high _ _ (.Load .Data) (Or.inr (Or.inl rfl)) h.cells.high
  have store := access.high _ _ (.Store .Data) (Or.inr (Or.inr (Or.inl rfl))) h.cells.high
  have loop := (exchange h.cells).run (prepared s d va).regs 0 1 cpu cfg hc access
    (BootWindow.ram h.cells.valid) load store rfl (compare h.cells (s.regs.set 2 (frame d))) (.inl rfl)
  apply Atomic.Update.liftWord (s := prepared s d va) (write_ok w 1)
  exact loop

end M0.Runtime.Kspace.Table.Boot.KernelOnce
