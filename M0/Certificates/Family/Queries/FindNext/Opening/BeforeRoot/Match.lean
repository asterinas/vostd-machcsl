import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Name

/-! After reading the empty name, validate it and compare the two
empty components. The two zero-length memcmp calls and the split
iterator are part of the same linked instruction trace. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536
local instance splitWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {r : Regs} {j : Nat}

namespace Input
variable (x : Input)

def alignName := rv_pc% KA.nodeFind [106]
def alignDone := rv_pc% KA.nodeFind [113]
def matchEmpty := rv_pc% KA.nodeFind [118]
def splitDone := rv_pc% KA.nodeFind [191]
def haveKey := rv_pc% KA.nodeFind [192]
def testRemaining := rv_pc% KA.nodeFind [277]
def finalCheck := rv_pc% KA.nodeFind [279]

def steps (pc : PAddr) (s : Model) (n : Nat) :=
  Static.run x.mask x.data pc s n

def result (pc : PAddr) (s : Model) (n : Nat) :=
  ((x.steps pc s n).getD (pc,s)).2

def utf8 := x.result saveName x.validated 5
def aligns := x.result alignName x.utf8 1
def planning := x.result alignDone x.aligns 1
def splitOut := x.result matchEmpty x.planning 15
def key := x.result haveKey x.splitOut 12

theorem validate : x.steps saveName x.validated 5 = some (alignName,x.utf8) := by kernel_rfl

theorem align : x.steps alignName x.utf8 1 =
    some ((if bcond .BGEU x.left 4 then alignDone else rv_pc% KA.nodeFind [111]),x.aligns) := by
  kernel_rfl

theorem plan : x.steps alignDone x.aligns 1 =
    some ((if bcond .BLTU (addr (x.limit-x.j-4)) 4 then rv_pc% KA.nodeFind [119] else matchEmpty),x.planning) := by
  kernel_rfl

theorem split : x.steps matchEmpty x.planning 15 = some (splitDone,x.splitOut) := by kernel_rfl

theorem returned : x.splitOut.regs.get 10 = .ptr ((0+(addr x.j+4))+0) := by kernel_rfl

theorem choose : x.steps haveKey x.splitOut 12 = some (testRemaining,x.key) := by kernel_rfl

def last := x.result testRemaining x.key 1

theorem enough : x.steps testRemaining x.key 1 =
    some ((if bcond .BLTU x.body 4 then rv_pc% KA.nodeFind [236] else finalCheck),x.last) := by
  kernel_rfl

theorem enough' : x.steps finalCheck x.last 1 =
    some ((if bcond .BLTU (addr (x.limit-x.j-4)) 4 then rv_pc% KA.nodeFind [281] else Padding.enter),
      x.last) := by
  kernel_rfl

private def existsCode := rv_sites% KA.snapshot [splitDone,haveKey]

private theorem pointer {d : Data} {s : Model} (p : PAddr)
    (ptr : s.regs.get 10 = .ptr p) (bound : p.toNat < 2^32) :
    Family.step mask d splitDone s = some (haveKey,s) := by
  cases s with
  | mk regs cs =>
    change regs.get 10 = _ at ptr
    change Family.sites mask d splitDone ⟨regs,cs⟩ existsCode = _
    unfold existsCode
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d splitDone haveKey ⟨regs,cs⟩
      (.core (.simple (.branch .BEQ 10 0 118)))).bind _ = _
    simp only [act,Regs.core,Regs.simple,ptr,show regs.get 0 = .lit 0 from rfl,Value.test,
      bound,and_true,ite_true]
    rfl

variable {x}

theorem Valid.body (h : x.Valid) : x.body = addr (x.limit-(x.j+8)) := by
  have a := h.lower
  have b := h.room
  rw [Input.body,BitVec.sub_sub,BitVec.add_comm (4:PAddr) x.used,← BitVec.sub_sub,← BitVec.sub_eq_add_neg]
  have eq : x.total-x.used = addr (x.limit-x.j) := by
    rw [total,used,BitVec.sub_eq_add_neg]
    exact adjusted a (by omega)
  rw [eq,BitVec.sub_eq_add_neg (addr (x.limit-x.j)) 4,
    BitVec.sub_eq_add_neg (addr (x.limit-x.j) + (-4)) 4,
    minus (by omega : 4 ≤ x.limit-x.j),minus (by omega : 4 ≤ x.limit-x.j-4)]
  rw [show x.limit-x.j-4-4 = x.limit-(x.j+8) by omega]

private theorem real {pc pc' : PAddr} {s t : Model} {n : Nat}
    (h : x.steps pc s n = some (pc',t)) :
    Family.run x.mask x.data pc s n = some (pc',t) := by
  rwa [steps,Static.run_eq] at h

theorem Valid.matched (h : x.Valid) :
    Family.run x.mask x.data beginName x.entry 40 = some (Padding.enter,x.last) := by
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
  have checked := x.align
  have plan := x.plan
  have check := x.enough
  have last := x.enough'
  rw [full,ite_eq_left rfl] at checked
  rw [lt,ite_eq_right (by decide : false ≠ true)] at plan last
  rw [room,ite_eq_right (by decide : false ≠ true)] at check
  have present := pointer (mask:=x.mask) (d:=x.data) _ x.returned (by
    have eq : (0+(addr x.j+4))+0 = addr (x.j+4) :=
      (BitVec.add_zero _).trans ((BitVec.zero_add _).trans (SkipTail.add4 _))
    rw [eq]; exact bound)
  exact thenRun h.read (thenRun (real x.validate) (thenRun (real checked)
    (thenRun (real plan) (thenRun (real x.split) (thenRun (single present)
      (thenRun (real x.choose) (thenRun (real check) (real last))))))))

end Input

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
