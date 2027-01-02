import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Proof
import M0.Certificates.Family.Queries.FindNext.Ordinary.Advance

/-! Check that the stream contains a complete tag before entering
the first NOP loop. The prefix through the path separator is static. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {start j k limit stop len : Nat}

open Padding (Pads)

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

def setup := rv_pc% KA.nodeFind [38]
private def setupCode := rv_sites% KA.snapshot [setup,enter]

def loaded (s : Model) (start limit : Nat) : Model :=
  ⟨(s.regs.set 23 (.lit (addr (limit-start)))).set 12 (.lit 4),s.cells⟩

theorem setupStep {cur : PAddr} (cursor : s.regs.get 9 = .lit cur)
    (pos : Position s.cells cur start (limit-start)) (room : start+4 ≤ limit) (small : limit < 2^63) :
    Family.step mask d setup s = some (enter,loaded s start limit) := by
  change Family.sites mask d setup s setupCode = _
  cases s with
  | mk r cs =>
    unfold setupCode
    rw [load 23 9 8 (.lit (addr (limit-start))) cursor pos.left.load,
      M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 4,
      SkipEnter.Validate.branch .BLTU 23 12 0x22c (addr (limit-start)) (addr 4)
        (rv_pc% KA.nodeFind [236]) enter rfl rfl,Ordinary.notLt (by omega) (by omega)]
    rfl

theorem startScan {cur : PAddr} (src : Source d dt)
    (cursor : s.regs.get 9 = .lit cur) (pos : Position s.cells cur start (limit-start))
    (pads : Pads dt mask start stop) (room : stop+4 ≤ limit) (small : limit < 2^63)
    (tag : Word dt mask stop 1) :
    ∃ n t, Family.run mask d setup s n = some (beginName,t) ∧
      Current t start stop limit ∧ Stable (loaded s start limit) t := by
  have ready : Start (loaded s start limit) cur start limit := ⟨cursor,rfl,rfl,pos⟩
  obtain ⟨n,t,scan,h,same⟩ := run src pads room small tag ready
  have := pads.bound
  refine ⟨n+1,t,?_,h,same⟩
  rw [Family.run,setupStep cursor pos (by omega) small,Option.bind_some]
  exact scan

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
