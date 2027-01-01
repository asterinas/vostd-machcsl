import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Frame
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Borrow.Segment.Stores

/-! The request is a present, untracked item. The low bit chooses
the physical-address variant, bypassing descriptor-to-page conversion. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {l : Page} {a guard pte idx : PAddr} {m : Memory} {exec : Bool}

variable {old pa va : PAddr} {i : Nat}
open PadIntegral (move literal branch)

def pushed (s : State) (d : Nat) : State :=
  let r := s.regs.set 2 (sp d)
  ⟨r,install s.mem (assignments r slots)⟩

def loaded (s : State) (d : Nat) : State :=
  ((s.set 8 (parent d + 24)).set 11 1).set 13 1

def tested (s : State) : State := ((s.set 14 1).set 15 1).set 15 1

def unpacked (s : State) (d : Nat) (l : Page) (pa : PAddr) : State :=
  let t := ((s.set 15 2).set 16 l.tag).set 17 pa
  (t.set 5 (Stack.addr d + 210)).set 15 2

def current (s : State) (d : Nat) (l : Page) (pa : PAddr) :=
  unpacked (tested (loaded (pushed s d) d)) d l pa

theorem pushRun (h : Ready b s a d l old pa i va exec) :
    Early.run entry s push imageBank = some (loadPC,pushed s d) := by
  have adj : s.regs.get 2 + (-48) = sp d := by rw [h.stack,h.layout.ptr]
  have cells := StackStores.ready (assignments (s.regs.set 2 (sp d)) slots)
    h.space h.layout.saves.ready
  apply Instruction.link (ops :=
    ⟨entry,savePC,.core (.simple (.addi 2 2 (-48)))⟩ :: (storeOps savePC slots ++ [])) (by kernel_rfl)
  erw [PadIntegral.adjust (sp d) (by exact adj),Borrow.push cells]
  rfl

theorem Layout.pushEdit (r : Layout d) (s : State) :
    Writes s.mem (pushed s d).mem (physical (sp d)) 48 := by
  have edit : Writes s.mem (pushed s d).mem (physical (sp d + 24)) 24 :=
    StackStores.footprint _ (assignments (s.regs.set 2 (sp d)) slots) _ _ r.saves.bounds
  have base := r.base
  have addr : (physical (sp d + 24)).toNat = initStackPA.toNat + (depth d + 24) := r.saves.start
  exact edit.widen (by omega) (by omega)

theorem loadRun (call : s.regs.get 11 = parent d + 24)
    (item : s.regs.get 12 = Stack.addr d + 208) (request : Enter.RequestFor s.mem d l pa exec) :
    Early.run loadPC s load imageBank = some (tagPC,loaded s d) := by
  have ptr : s.regs.get 12 + 0#64 = Stack.addr d + 208 := by rw [item,BitVec.add_zero]
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [move (parent d + 24) (by exact call),
    PadIntegral.load (op := .lbu) request.present (by exact ptr),literal 1,
    branch (dest := tagPC) true (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem tagRun (tagged : s.regs.get 11 = 1) (one : s.regs.get 13 = 1) :
    Early.run tagPC s tag imageBank = some (itemPC,tested s) := by
  have narrow : s.regs.get 13 &&& 255 = 1 := by rw [one]; rfl
  have bit : s.regs.get 11 &&& 1 = 1 := by rw [tagged]; rfl
  apply Instruction.link (ops := rv_ops% tag) (by kernel_rfl)
  erw [Caller.andi 1 (by exact narrow),
    branch (dest := tablePC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
    literal 1,
    branch (dest := nonePC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl),
    Caller.andi 1 (by exact bit),
    branch (dest := trackedPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem itemRun (base : s.regs.get 12 = Stack.addr d + 208)
    (request : Enter.RequestFor s.mem d l pa exec) :
    Early.run itemPC s item imageBank = some (flagsPC,unpacked s d l pa) := by
  have off (i : Nat) :
      s.regs.get 12 + BitVec.ofNat 64 i = Stack.addr d + BitVec.ofNat 64 (208 + i) := by
    rw [base,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  apply Instruction.link (ops := rv_ops% item) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) request.kind (by exact off 4),
    PadIntegral.load (op := .lbu) request.level (by exact off 1),
    PadIntegral.load (op := .ld) request.address (by exact off 8),
    Steps.addi (Stack.addr d + 210) (by exact off 2),
    Caller.andi 2 (by kernel_rfl),Steps.jump flagsPC]
  rfl

theorem prefixRun (h : Ready b s a d l old pa i va exec) :
    Early.run entry s (push ++ unpack) imageBank = some (flagsPC,current s d l pa) := by
  have request := h.layout.request h.request (h.layout.pushEdit s)
  have first := loadRun (s := pushed s d) h.entryPtr h.item request
  have test := tagRun (s := loaded (pushed s d) d) rfl rfl
  have last := itemRun (s := tested (loaded (pushed s d) d)) h.item request
  exact Early.run_chain (pushRun h) (Early.run_chain (Early.run_chain first test) last)

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
