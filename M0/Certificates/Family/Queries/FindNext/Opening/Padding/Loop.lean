import M0.Certificates.Family.Queries.FindNext.Opening.Padding.Proof

/-! Iterate over any number of leading NOPs. A successful lookup
guarantees a following tag and justifies the signed back edge. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

private theorem scan (src : Source d dt) (pads : Pads dt mask j stop)
    (frm : Space d a) (room : stop+4 ≤ limit) (small : limit < 2^63)
    (tag : Word dt mask stop 1 ∨ Word dt mask stop 3) (live : Scan s a j limit) :
    ∃ n t, Family.run mask d probe s (n+1) = some (test,t) ∧
      Live t a ∧ Position t.cells a.cursor stop (limit-stop) ∧
      parentSlice t.regs = (.ptr (addr stop),.lit (addr (limit-stop))) ∧
      Saved s t a := by
  induction pads generalizing s with
  | @nil stop =>
    have tagStep : ∃ u, Family.step mask d probe s = some (done,u) ∧
        Scan u a stop limit ∧ u.cells = s.cells := by
      rcases tag with hit | hit
      · exact read src live hit (by decide)
      exact read src live hit (by decide)
    obtain ⟨u,step,h,same⟩ := tagStep
    obtain ⟨t,exit,ready,pos,parent,kept⟩ := finish (mask:=mask) (d:=d) h
    refine ⟨1,t,?_,ready,pos,parent,Saved.trans (t:=u) ?_ kept⟩
    · rw [Family.run,step,Option.bind_some,Family.run,exit,Option.bind_some,Family.run]
    unfold Saved
    rw [same]
    exact fun _ _ _ _ slot => slot
  | more word rest ih =>
    obtain ⟨u,step,h,same⟩ := read src live word (by decide)
    have := rest.bound
    obtain ⟨v,back,again,save⟩ := write (mask:=mask) h frm (by omega) small
    obtain ⟨n,t,loop,ready,pos,parent,kept⟩ := ih room tag again
    refine ⟨n+2,t,?_,ready,pos,parent,Saved.trans (t:=u) ?_ (save.trans kept)⟩
    · rw [Family.run,step,ite_eq_left rfl,Option.bind_some,Family.run,back,Option.bind_some]
      exact loop
    unfold Saved
    rw [same]
    exact fun _ _ _ _ slot => slot

theorem run {total before : PAddr} (src : Source d dt) (pads : Pads dt mask j stop)
    (frm : Space d a) (room : stop+4 ≤ limit) (small : limit < 2^63)
    (tag : Word dt mask stop 1 ∨ Word dt mask stop 3) (pre : Entry s a j limit total before) :
    ∃ n t, Family.run mask d enter s n = some (test,t) ∧
      Live t a ∧ Position t.cells a.cursor stop (limit-stop) ∧
      parentSlice t.regs = (.ptr (addr stop),.lit (addr (limit-stop))) ∧
      Saved s t a := by
  have := pads.bound
  obtain ⟨u,step,live,same⟩ := prepare (mask:=mask) (d:=d) pre (by omega)
  obtain ⟨n,t,loop,ready,pos,parent,kept⟩ := scan src pads frm room small tag live
  refine ⟨n+1,t,?_,ready,pos,parent,Saved.trans (t:=u) ?_ kept⟩
  · rw [Family.run,step]
    rw [Family.run] at loop
    exact loop
  unfold Saved
  rw [same]
  exact fun _ _ _ _ slot => slot

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
