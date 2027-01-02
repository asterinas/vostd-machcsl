import M0.Certificates.Family.Queries.FindNext.Opening.Steps

/-! The property loop leaves the stream at the first BEGIN_NODE. Both
the iteration count and the number of machine blocks are outputs. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipProperty (ABI)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

private def guardCode := rv_sites% KA.snapshot [guardChild,FindTail.inspect]

private theorem descend (src : Source d dt) (h : Live s a) (pos : Position s.cells a.cursor j (limit-j))
    (room : j+4 ≤ limit) (small : limit < 2^64) (tag : Word dt mask j 1) :
    ∃ t, Family.run mask d child s 3 = some (FindTail.descend,t) ∧
      Ready t a.stack a.cursor a.out a.key j limit ∧ Kept s t a := by
  cases s with
  | mk r cs =>
    let u := (r.set 20 (.lit 4)).set 21 (.lit 0x01000000)
    let v := u.set 10 (.lit (addr (limit-j)))
    have init : Family.step mask d child ⟨r,cs⟩ = some (guardChild,⟨u,cs⟩) := by unfold u; kernel_rfl
    have guard : Family.step mask d guardChild ⟨u,cs⟩ = some (FindTail.inspect,⟨v,cs⟩) := by
      change Family.sites mask d guardChild ⟨u,cs⟩ guardCode = _
      unfold guardCode
      rw [load 10 9 8 (.lit (addr (limit-j))) (by exact h.cursor) pos.left.load,
        SkipEnter.Validate.branch (r:=v) .BLTU 10 20 0x1efa (addr (limit-j)) (addr 4)
          FindTail.miss FindTail.inspect rfl rfl,Ordinary.notLt (by omega) (by omega)]
      rfl
    have args : FindTail.Input d ⟨v,cs⟩ a.cursor a.out j (limit-j) :=
      ⟨h.cursor,h.result,rfl,rfl,pos.ptr.load⟩
    obtain ⟨t,step,same,keep⟩ := FindTail.immediate src args tag
    refine ⟨t,?_,⟨(keep 2 (by decide)).trans h.stack,(keep 8 (by decide)).trans h.result,
      (keep 9 (by decide)).trans h.cursor,(keep 18 (by decide)).trans h.device,keep 20 (by decide),
      keep 21 (by decide),(keep 22 (by decide)).trans h.path,(keep 24 (by decide)).trans h.width,
      by rw [same];exact pos⟩,⟨Prod.ext (keep 19 (by decide)) (keep 26 (by decide)),?_⟩⟩
    · rw [Family.run,init,Option.bind_some,Family.run,guard,Option.bind_some,Family.run,
        step,Option.bind_some,Family.run]
    rw [same]
    exact fun _ _ _ _ slot => slot

open SkipEnter.Properties (Items)

/-- The ABI, stack extent and read-only descriptor are fixed for the
call. Only the property headers and names are read on each iteration. -/
theorem run (items : Items dt mask limit true j stop) (src : Source d dt)
    (ro : Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask)
    (desc : SkipProperty.Descriptor d dt) (space : Space d a)
    (small : limit < 2^64) (room : stop+4 ≤ limit) (tag : Word dt mask stop 1)
    (h : Live s a) (pos : Position s.cells a.cursor j (limit-j)) :
    ∃ n t, Family.run mask d test s n = some (FindTail.descend,t) ∧
      Ready t a.stack a.cursor a.out a.key stop limit ∧ Kept s t a := by
  induction items generalizing s with
  | done =>
    obtain ⟨u,step,live,same,parent⟩ := inspect src h pos tag (by decide)
    obtain ⟨t,path,ready,kept⟩ := descend src live (by rw [same];exact pos) room small tag
    refine ⟨3+1,t,?_,ready,Kept.trans (t:=u) ⟨parent,?_⟩ kept⟩
    · rw [Family.run,step,ite_eq_right (by decide : (1:Nat) ≠ 3),Option.bind_some]; exact path
    rw [same]
    exact fun _ _ _ _ slot => slot
  | @more j mid stop key _ item tail ih =>
    obtain ⟨u,tagStep,live,same,parent⟩ := inspect src h pos item.tag (by decide)
    obtain ⟨v,callStep,args,eq,_⟩ := invoke (mask:=mask) (d:=d) live
    have saved := eq.trans same
    obtain ⟨m,w,body,ret,cursor,_,high,kept⟩ := SkipProperty.parse src ro desc (space.area _)
      space.buffer item args (by rw [saved];exact pos)
    rw [Ascii.jump_eq (show (abi a (u.regs.get 19)).ra.toNat % 2 = 0 by
      change back.toNat % 2 = 0; decide +kernel)] at body
    have stable := (High.step callStep (by kernel_rfl)).trans high
    have returned : Live w a :=
      ⟨ret.stack,ret.s0,ret.s1,ret.s2,stable.s4.trans live.prop,stable.s5.trans live.bound,
       stable.s6.trans live.path,stable.s8.trans live.width⟩
    have bound := tail.bound
    obtain ⟨x,guard,again,eq',parent'⟩ := reload (mask:=mask) (d:=d)
      returned cursor (by omega) (by omega)
    obtain ⟨n,t,rest,ready,out⟩ := ih room tag again (by rw [eq'];exact cursor)
    have hold : Kept s x a := by
      refine ⟨parent'.trans ((Prod.ext ret.bound stable.s10).trans parent),?_⟩
      rw [saved] at kept
      rw [eq']
      exact kept
    refine ⟨m+(n+1)+1+1,t,?_,ready,hold.trans out⟩
    rw [Family.run,tagStep,ite_eq_left rfl,Option.bind_some,Family.run,callStep,Option.bind_some,
      run_split,body,Option.bind_some]
    change Family.run mask d back w (n+1) = _
    rw [Family.run,guard,Option.bind_some]
    exact rest

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields
