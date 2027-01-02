import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Retry.Spec

/-! Check the second call's machine state at each conditional branch.
The register values and changed frame differ from the first lookup.
The stream, branch arithmetic and byte-level tag checks are shared. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
local instance retryProofWindow : Stack.Window := .whole

open private M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Input.untilRead
  from M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Name
open private M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Input.pointer
  from M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Match

namespace Input
variable (x : Input)

def retryData := Retry.guarded (Reloc.Args.data x.img x.dt) Success.initrd
def retryEntry := atName (Retry.seed Success.initrd x.r) x.r (Fdt.word x.dt 8) x.j (Opening.limit x.dt)
def retryBeforeRead := ((Static.sites x.mask x.retryData beginName x.retryEntry
    M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Input.untilRead).getD
  (beginName,x.retryEntry)).2

theorem retryMove :
    Static.step x.mask x.retryData beginName x.retryEntry =
      some ((if bcond .BEQ (x.total + (-4)) x.used then rv_pc% KA.nodeFind [84] else probeName),
        x.retryBeforeRead) := by kernel_rfl

def retryBeforeByte := ((Static.step x.mask x.retryData probeName x.retryBeforeRead).getD
  (beginName,x.retryEntry)).2

theorem retryLoadPtr :
    Static.step x.mask x.retryData probeName x.retryBeforeRead = some (readName,x.retryBeforeByte) ∧
      x.retryBeforeByte.regs.get 14 = .ptr (addr x.j+4) := by
  constructor
  · kernel_rfl
  rw [←BitVec.zero_add (addr x.j + 4)]
  kernel_rfl

variable {x}

def retryValidated (x : Input) : Model := ⟨x.retryBeforeByte.regs.set 15 (.lit 0),x.retryBeforeByte.cells⟩

theorem Valid.retryRead (h : x.Valid) :
    Family.run x.mask x.retryData beginName x.retryEntry 3 = some (saveName,x.retryValidated) := by
  have a := h.room
  have b := h.inside
  have c := h.small
  have src : Source x.retryData x.dt := ⟨rfl,rfl,by omega⟩
  have one := x.retryMove
  have two := x.retryLoadPtr.1
  rw [Static.step_eq,h.more] at one
  rw [Static.step_eq] at two
  have three := empty src h.name (by omega) x.retryLoadPtr.2
  have first : Family.step x.mask x.retryData beginName x.retryEntry = some (probeName,x.retryBeforeRead) := one
  exact thenRun (single first) (thenRun (single two) (single three))

variable (x)

def retrySteps (pc : PAddr) (s : Model) (n : Nat) :=
  Static.run x.mask x.retryData pc s n

def retryResult (pc : PAddr) (s : Model) (n : Nat) :=
  ((x.retrySteps pc s n).getD (pc,s)).2

def retryUtf8 := x.retryResult saveName x.retryValidated 5
def retryAligns := x.retryResult alignName x.retryUtf8 1
def retryPlanning := x.retryResult alignDone x.retryAligns 1
def retrySplitOut := x.retryResult matchEmpty x.retryPlanning 15
def retryKey := x.retryResult haveKey x.retrySplitOut 12

theorem retryValidate : x.retrySteps saveName x.retryValidated 5 = some (alignName,x.retryUtf8) := by kernel_rfl

theorem retryAlign : x.retrySteps alignName x.retryUtf8 1 =
    some ((if bcond .BGEU x.left 4 then alignDone else rv_pc% KA.nodeFind [111]),x.retryAligns) := by
  kernel_rfl

theorem retryPlan : x.retrySteps alignDone x.retryAligns 1 =
    some ((if bcond .BLTU (addr (x.limit-x.j-4)) 4 then rv_pc% KA.nodeFind [119] else matchEmpty),x.retryPlanning) := by
  kernel_rfl

theorem retrySplit : x.retrySteps matchEmpty x.retryPlanning 15 = some (splitDone,x.retrySplitOut) := by kernel_rfl

theorem retryReturned : x.retrySplitOut.regs.get 10 = .ptr ((0+(addr x.j+4))+0) := by kernel_rfl

theorem retryChoose : x.retrySteps haveKey x.retrySplitOut 12 = some (testRemaining,x.retryKey) := by kernel_rfl

def retryLast := x.retryResult testRemaining x.retryKey 1

theorem retryEnough : x.retrySteps testRemaining x.retryKey 1 =
    some ((if bcond .BLTU x.body 4 then rv_pc% KA.nodeFind [236] else finalCheck),x.retryLast) := by
  kernel_rfl

theorem retryEnough' : x.retrySteps finalCheck x.retryLast 1 =
    some ((if bcond .BLTU (addr (x.limit-x.j-4)) 4 then rv_pc% KA.nodeFind [281] else Padding.enter),
      x.retryLast) := by
  kernel_rfl

variable {x}

private theorem retryReal {pc pc' : PAddr} {s t : Model} {n : Nat}
    (h : x.retrySteps pc s n = some (pc',t)) :
    Family.run x.mask x.retryData pc s n = some (pc',t) := by
  rwa [retrySteps,Static.run_eq] at h

theorem Valid.retryMatched (h : x.Valid) :
    Family.run x.mask x.retryData beginName x.retryEntry 40 = some (Padding.enter,x.retryLast) := by
  have a := h.room
  have b := h.inside
  have c := h.small
  have lt : bcond .BLTU (addr (x.limit-x.j-4)) 4 = false :=
    Ordinary.notLt (n:=4) (by omega) (by omega)
  have full : bcond .BGEU x.left 4 = true := by
    rw [h.length]
    simp only [bcond] at lt ⊢
    simp only [lt,Bool.not_false]
  have room : bcond .BLTU x.body 4 = false := by
    rw [h.body]
    exact Ordinary.notLt (n:=4) (by omega) (by omega)
  have bound : (addr (x.j+4)).toNat < 2^32 := by
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have checked := x.retryAlign
  have plan := x.retryPlan
  have check := x.retryEnough
  have last := x.retryEnough'
  rw [full,ite_eq_left rfl] at checked
  rw [lt,ite_eq_right (by decide : false ≠ true)] at plan last
  rw [room,ite_eq_right (by decide : false ≠ true)] at check
  have present := M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot.Input.pointer
    (mask:=x.mask) (d:=x.retryData) _ x.retryReturned (by
    have eq : (0+(addr x.j+4))+0 = addr (x.j+4) :=
      (BitVec.add_zero _).trans ((BitVec.zero_add _).trans (SkipTail.add4 _))
    rw [eq]; exact bound)
  exact thenRun h.retryRead (thenRun (retryReal x.retryValidate) (thenRun (retryReal checked)
    (thenRun (retryReal plan) (thenRun (retryReal x.retrySplit) (thenRun (single present)
      (thenRun (retryReal x.retryChoose) (thenRun (retryReal check) (retryReal last))))))))

end Input

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
