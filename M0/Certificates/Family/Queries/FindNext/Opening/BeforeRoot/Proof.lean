import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Loop

/-! End-to-end register-only scan of the optional NOPs between the
structure offset and the root BEGIN_NODE. The signed back edge and all
four bytes of every tag are justified from the decoded token bounds. -/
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

private theorem scan (src : Source d dt) (pads : Pads dt mask j stop)
    (bound : start ≤ j) (room : stop+4 ≤ limit) (small : limit < 2^63)
    (tag : Word dt mask stop 1) (live : Scan s start j limit) :
    ∃ n t, Family.run mask d probe s (n+1) = some (beginName,t) ∧
      Current t start stop limit ∧ Stable s t := by
  induction pads generalizing s with
  | nil =>
    obtain ⟨u,step,h,same⟩ := read src bound live tag (.inl rfl)
    obtain ⟨t,exit,ready,kept⟩ := root (d:=d) (mask:=mask) h
    refine ⟨1,t,?_,ready,same.trans kept⟩
    rw [Family.run,step,ite_eq_right (by decide : (1:Nat) ≠ 4),Option.bind_some,
      Family.run,exit,Option.bind_some,Family.run]
  | more word rest ih =>
    obtain ⟨u,step,h,same⟩ := read src bound live word (.inr rfl)
    have := rest.bound
    obtain ⟨v,back,again,keep⟩ := skip (d:=d) (mask:=mask) h bound (by omega) small
    obtain ⟨n,t,loop,ready,kept⟩ := ih (by omega) room tag again
    refine ⟨n+2,t,?_,ready,same.trans (keep.trans kept)⟩
    rw [Family.run,step,ite_eq_left rfl,Option.bind_some,Family.run,back,Option.bind_some]
    exact loop

theorem run {cur : PAddr} (src : Source d dt) (pads : Pads dt mask start stop)
    (room : stop+4 ≤ limit) (small : limit < 2^63)
    (tag : Word dt mask stop 1) (pre : Start s cur start limit) :
    ∃ n t, Family.run mask d enter s n = some (beginName,t) ∧
      Current t start stop limit ∧ Stable s t := by
  have := pads.bound
  obtain ⟨u,step,live,same⟩ := prepare (mask:=mask) (d:=d) pre (by omega)
  obtain ⟨n,t,loop,ready,kept⟩ := scan src pads (Nat.le_refl _) room small tag live
  refine ⟨n+1,t,?_,ready,same.trans kept⟩
  rw [Family.run,step]
  rw [Family.run] at loop
  exact loop

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
