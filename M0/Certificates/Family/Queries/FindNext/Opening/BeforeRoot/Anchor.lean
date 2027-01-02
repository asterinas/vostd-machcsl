import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Normal
import M0.Certificates.Family.Queries.FindNext.Success.Sites

/-! Proposed live stack for the slash separator of /chosen. Only the
path separator is read before setup. Linked checks the entire proposed
state against the actual ELF for every dt and mask, once per image. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable {img : Image} {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {start j k limit stop len : Nat}

open Padding (Pads)
local instance nameWindow : Stack.Window := .whole


def anchor (dt : File) : Cut :=
  let data : Data := ⟨Dtb.byte dt,dt.size,fun _ => 47,Reloc.Args.writable,Reloc.Args.extra dt⟩
  (Family.advance ⟨⟨0,0⟩,[]⟩ data (Reloc.Args.start dt) 19).getD (Reloc.Args.start dt)

def Linked (img : Image) : Prop :=
  ∀ dt mask, Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) 19 = some (anchor dt)

/-- The prefix supplies a dynamic structure pointer and length. -/
theorem cursor (dt : File) :
    (anchor dt).pc = setup ∧ (anchor dt).model.regs.get 9 = .lit Success.arguments.cursor ∧
    Position (anchor dt).model.cells Success.arguments.cursor (Fdt.word dt 8) (Fdt.word dt 36) := by
  refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals kernel_rfl

def initial (dt : File) (r : Regs) (j : Nat) :=
  atName (anchor dt).model r (Fdt.word dt 8) j (Opening.limit dt)

theorem reach (link : Linked img) (src : Source (Reloc.Args.data img dt) dt)
    (pads : Pads dt mask (Fdt.word dt 8) j)
    (room : j+4 ≤ Opening.limit dt) (small : Opening.limit dt < 2^63)
    (tag : Word dt mask j 1) :
    ∃ n r, Family.run mask (Reloc.Args.data img dt) (anchor dt).pc (anchor dt).model n =
      some (beginName,initial dt r j) ∧
      Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) 19 = some (anchor dt) := by
  obtain ⟨pc,cur,pos⟩ := cursor dt
  rw [show Fdt.word dt 36 = Opening.limit dt - Fdt.word dt 8 from
    (Nat.add_sub_cancel_left _ _).symm] at pos
  obtain ⟨n,t,path,h,same⟩ := startScan src cur pos pads room small tag
  exact ⟨n,t.regs,by rw [pc]; exact path.trans (congrArg (fun u => some (beginName,u)) (h.eq same)),
    link dt mask⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
