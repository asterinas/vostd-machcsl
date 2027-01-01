import M0.Certificates.Family.Queries.SkipEnter.Properties.Items
import M0.Certificates.Family.Queries.SkipEnter.Properties.Repeat

/-! The same recursive argument handles the first and all subsequent
property tests. Each successful iteration skips exactly one payload and
its padding, regardless of its length or contents. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len k limit stop : Nat}

variable {enabled initial : Bool} {mid depth : Nat}

private def test (initial : Bool) := if initial then SkipReturn.property else check

private theorem enter (src : Source d dt) (h : Parent s sp cur caller)
    (live : initial = false → Live s sp cur caller) (pos : Position s.cells cur j len)
    (tag : Word dt mask j 3) :
    ∃ n t, Family.run mask d (test initial) s n = some (call,t) ∧
      Live t sp cur caller ∧ High s.regs t.regs ∧ t.cells = s.cells := by
  cases initial with
  | true => exact ⟨2,first src h pos tag⟩
  | false =>
    obtain ⟨t,step,ready,_,same⟩ := repeatWord src (live rfl) pos tag (by decide)
    refine ⟨1,t,?_,ready,High.step step (by kernel_rfl),same⟩
    change Family.run mask d check s 1 = _
    rw [Family.run,step,ite_eq_left rfl,Option.bind_some,Family.run]

private theorem finish (src : Source d dt) (h : Parent s sp cur caller)
    (live : initial = false → Live s sp cur caller) (pos : Position s.cells cur j len)
    (tag : Word dt mask j k) (kind : k = 1 ∨ k = 2 ∨ k = 4) :
    ∃ t, Family.step mask d (test initial) s = some (inspect,t) ∧
      Parent t sp cur caller ∧ t.regs.get 10 = s.regs.get 10 ∧ t.cells = s.cells := by
  cases initial with
  | true => exact SkipReturn.noProperties src h pos.ptr.load tag kind
  | false =>
    obtain ⟨t,step,ready,left,same⟩ := repeatWord src (live rfl) pos tag (by omega)
    rw [ite_eq_right (show k ≠ 3 by omega)] at step
    exact ⟨t,step,ready.toParent,left,same⟩

private theorem loop (items : Items dt mask limit enabled j stop) (src : Source d dt)
    (parser : Parser d dt mask sp cur caller limit enabled) (small : limit < 2^64)
    (room : stop+4 ≤ limit) (tag : Word dt mask stop k) (kind : k = 1 ∨ k = 2 ∨ k = 4)
    (h : Parent s sp cur caller) (live : initial = false → Live s sp cur caller)
    (pos : Position s.cells cur j (limit-j)) (left : s.regs.get 10 = .lit (addr (limit-j))) :
    ∃ n t, Family.run mask d (test initial) s n = some (inspect,t) ∧
      Parent t sp cur caller ∧ Position t.cells cur stop (limit-stop) ∧
      t.regs.get 10 = .lit (addr (limit-stop)) ∧ High s.regs t.regs ∧ Protected s.cells t.cells sp cur := by
  induction items generalizing s initial with
  | done =>
    obtain ⟨t,step,ready,count,same⟩ := finish src h live pos tag kind
    refine ⟨1,t,?_,ready,by rw [same];exact pos,count.trans left,
      High.step step (by cases initial <;> kernel_rfl),?_⟩
    · rw [Family.run,step,Option.bind_some,Family.run]
    rw [same]
    exact fun _ _ _ _ slot => slot
  | @more j mid stop key useProps item tail ih =>
    obtain ⟨n,u,pre,ready,head,eq⟩ := enter src h live pos item.tag
    obtain ⟨v,step,args,eq'⟩ := invoke (mask := mask) (d := d) ready
    have same := eq'.trans eq
    obtain ⟨m,w,parse,ret,cursor,body,kept⟩ := parser useProps item args (by rw [same];exact pos)
    have bound := tail.bound
    obtain ⟨x,reload,rest,count,unchanged⟩ := guard (mask := mask) (d := d)
      ret cursor (by omega) (by omega)
    obtain ⟨l,t,post,done,last,out,restored,protectedTail⟩ := ih room tag rest.toParent
      (initial := false) (fun _ => rest) (by rw [unchanged];exact cursor) count
    have before := (head.trans (High.step step (by kernel_rfl))).trans body
    have after := (High.step reload (by kernel_rfl)).trans restored
    refine ⟨n+(m+(l+1)+1),t,?_,done,last,out,before.trans after,?_⟩
    · rw [run_split,pre,Option.bind_some,Family.run,step,Option.bind_some,run_split,
        parse,Option.bind_some,Family.run,reload,Option.bind_some]
      exact post
    rw [same] at kept
    rw [unchanged] at protectedTail
    exact kept.trans protectedTail

theorem Items.run (items : Items dt mask limit enabled j stop) (src : Source d dt)
    (parser : Parser d dt mask sp cur caller limit enabled) (small : limit < 2^64)
    (room : stop+4 ≤ limit) (tag : Word dt mask stop k) (kind : k = 1 ∨ k = 2 ∨ k = 4)
    (h : Parent s sp cur caller) (pos : Position s.cells cur j (limit-j))
    (left : s.regs.get 10 = .lit (addr (limit-j))) :
    ∃ n t, Family.run mask d SkipReturn.property s n = some (inspect,t) ∧
      Parent t sp cur caller ∧ Position t.cells cur stop (limit-stop) ∧
      t.regs.get 10 = .lit (addr (limit-stop)) ∧ High s.regs t.regs ∧ Protected s.cells t.cells sp cur :=
  loop (initial := true) items src parser small room tag kind h (by intro bad;contradiction) pos left

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Properties
