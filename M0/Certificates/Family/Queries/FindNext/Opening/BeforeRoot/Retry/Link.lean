import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Retry.Frame

/-! The first matched path now ends before scanning the device tree for
the initrd. Recover the cursor by substitution and compose both runs. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
local instance retryLinkWindow : Stack.Window := .whole

namespace Retry

variable {img : Image} {dt : File} {mask : Mask} {j : Nat} {a : SiteInfo} {s t : Model}
  {shelf : Success.Shelf} {p : Pattern.Params}

open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution

def positions (s : Model) (a : SiteInfo) (dt : File) : Bool :=
  decide (s.regs.get 2 = .lit (sp a) ∧ s.regs.get 8 = .lit a.out ∧
    s.regs.get 9 = .lit a.cursor ∧ s.regs.get 10 = .lit (a.key.path-1) ∧
    s.regs.get 11 = .lit 0 ∧ s.regs.get 18 = .lit KA.deviceTree ∧
    legal (a.cursor+0) 8 Stack.localBank = true ∧ inStack (a.cursor+0) 8 = true ∧
    lookup (offset (a.cursor+0)) 8 s.cells = some (.ptr (addr (Fdt.word dt 8))) ∧
    legal (a.cursor+8) 8 Stack.localBank = true ∧ inStack (a.cursor+8) 8 = true ∧
    lookup (offset (a.cursor+8)) 8 s.cells = some (.lit (addr (Fdt.word dt 36)))) &&
  (scratch a).all (fun c => decide (lookup c.pos c.width s.cells = some c.value))

theorem supplied {σ : Regs} (ok : positions s a dt = true)
    (ext : Extends (Substitution.model σ s) t) :
    FrameAt t a ∧ SkipEnter.Position t.cells a.cursor (Fdt.word dt 8) (Fdt.word dt 36) := by
  obtain ⟨main,held⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨stack,out,cur,key,zero,tree,p1,p2,p3,l1,l2,l3⟩ := of_decide_eq_true main
  refine ⟨⟨ext.get stack,ext.get out,ext.get cur,ext.get key,ext.get zero,ext.get tree,?_⟩,
    ext.position ⟨⟨p1,p2,p3⟩,⟨l1,l2,l3⟩⟩⟩
  intro c memberTag
  have cst : Substitution.value σ c.value = c.value := by
    simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at memberTag
    rcases memberTag with rfl|rfl|rfl|rfl|rfl <;> rfl
  have known := M0.Runtime.Reloc.Family.Substitution.lookup σ
    (of_decide_eq_true (List.all_eq_true.mp held c memberTag))
  rw [cst] at known
  apply ext.sub
  exact member known

variable {stage : Success.Stage} {span : Success.Span} {n : Nat} {q : Cut}

theorem afterFirst (front : positions (stage.final.state.eval p) Success.initrd dt = true)
    (pre : Success.Entry Success.arguments img dt mask (Opening.limit dt) j n q)
    (code : stage.checked span Success.arguments = true)
    (points : span.points Success.arguments p j (Opening.limit dt))
    (avail : Success.Available stage.shelf Success.arguments p q.model.cells)
    (observed : stage.accepts span Success.arguments p mask img dt = true)
    (pc : stage.final.pc = setup)
    (slots : Success.holds shelf Success.initrd p (stage.final.state.eval p).cells false = true)
    (clear : covers (Reloc.Args.data img dt) Success.initrd shelf p = true)
    {k : Nat}
    (pads : Padding.Pads dt mask (Fdt.word dt 8) k)
    (tag : Word dt mask k 1) (name : SkipReturn.Label dt mask k (Opening.limit dt) [])
    (room : k+12 ≤ Opening.limit dt) (inside : Opening.limit dt ≤ dt.size)
    (small : dt.size < 2^32) :
    ∃ n t total used, Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) n = some t ∧
      t.pc = Padding.enter ∧ Padding.Entry t.model Success.initrd (k+8) (Opening.limit dt) total used ∧
      Success.Available shelf Success.initrd p t.model.cells := by
  obtain ⟨v,path,pc',ext⟩ := Success.Stage.transfer code pre points avail observed
  obtain ⟨base,cursor⟩ := supplied front ext
  obtain ⟨m,t,total,used,body,entry,saved⟩ := scan base cursor pads tag name room inside small
    ext.sep (Success.Available.later slots ext) clear
  have run : Family.advance mask (Reloc.Args.data img dt) v m = some (Cut.freeze Padding.enter t) := by
    rw [Family.advance,pc',pc,body,Option.map_some]
  refine ⟨_,_,total,used,maskCombine path run,rfl,?_⟩
  rw [Cut.thaw]
  exact ⟨entry,saved⟩

end Retry

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
