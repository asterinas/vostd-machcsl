import M0.Certificates.Family.Queries.FindTail.Spec

/-! From the second token onward the caller's remaining length includes
the previous token. Extra padding uses the existing linked NOP proof.
The first non-padding tag leaves its raw word in a4. -/
namespace M0.Runtime.Reloc.Family.Queries.FindTail
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word Tail BytesAt Writable saved storeStep addr add4 cancel4)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n out cur : PAddr} {j limit stop : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep M0.Runtime.Reloc.Family.Queries.Nop.addStep M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq from M0.Certificates.Family.Queries.Nop

open private M0.Runtime.Reloc.Family.Queries.Nop.consume M0.Runtime.Reloc.Family.Queries.Nop.enter from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipTail.assembled from M0.Certificates.Family.Queries.SkipTail.Scan

private def commit := rv_pc% KA.nodeFind [373]
private def commitCode := rv_sites% KA.snapshot [commit,save]
private def scanCode := rv_sites% KA.snapshot [Nop.readToken,save]

def Kept (r t : Regs) (kind : SkipTail.Next := .child) : Prop :=
  t.get 8 = r.get 8 ∧ t.get 9 = r.get 9 ∧ t.get 14 = .lit kind.raw ∧ t.get 2 = r.get 2

private theorem lastBlock (r : Regs) (kind : SkipTail.Next) :
    ∃ u, Family.sites mask d commit
      ⟨M0.Runtime.Reloc.Family.Queries.SkipTail.assembled r cs p n (addr kind.tag) kind.raw,cs⟩ commitCode =
        some (save,Nop.cursor u cs (p+4) (n+(-4))) ∧ Kept r u kind := by
  let t := ((M0.Runtime.Reloc.Family.Queries.SkipTail.assembled r cs p n (addr kind.tag) kind.raw).set 11 (.ptr (p+4))).set 10 (.lit (n+(-4)))
  have eq : Nop.cursor t cs (p+4) (n+(-4)) = ⟨t,cs⟩ :=
    M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq (Model.mk t cs) rfl rfl rfl rfl
  refine ⟨t,?_,rfl,rfl,rfl,rfl⟩
  unfold commitCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 4 (.ptr (p+4)),M0.Runtime.Reloc.Family.Queries.Nop.addStep 10 0xffc (.lit (n+(-4))),eq]
  cases kind <;> rfl

private theorem last (r : Regs) (kind : SkipTail.Next) (h : BytesAt mask d cs p (addr kind.tag)) :
    ∃ u, Family.step mask d Nop.readToken (Nop.cursor r cs p n) =
        some (save,Nop.cursor u cs (p+4) (n+(-4))) ∧ Kept r u kind := by
  change ∃ u, Family.sites mask d Nop.readToken ⟨(Nop.cursor r cs p n).regs,cs⟩ scanCode = _ ∧ _
  unfold scanCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 14 1 (.lit 0) h.1,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 15 2 (.lit 0) h.2.1,
    M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lb 16 3 (.lit (addr kind.tag)) h.2.2.1,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 17 0 (.lit 0) h.2.2.2]
  cases kind
  · exact lastBlock r .child
  exact lastBlock r .endNode

theorem scan {kind : SkipTail.Next} (src : Source d dt) (tail : Tail dt mask j stop kind)
    (room : stop+4 ≤ limit) (signed : limit < 2^63) (r : Regs) (cs : Cells) :
    ∃ u, Family.run mask d Nop.readToken (Nop.cursor r cs (addr j) (addr (limit-j+4)))
      (2*((stop-j)/4)+1) = some (save,Nop.cursor u cs (addr stop+4) (addr (limit-stop))) ∧
      Kept r u kind := by
  induction tail generalizing r with
  | @last j kind token =>
    obtain ⟨u,step,kept⟩ := last (n := addr (limit-j+4)) r kind
      (SkipTail.bytes src cs token (by cases kind <;> decide))
    rw [cancel4] at step
    refine ⟨u,?_,kept⟩
    rw [Nat.sub_self]
    change Family.run _ _ _ _ 1 = _
    rw [Family.run,step,Option.bind_some,Family.run]
  | @pad j stop kind token tail ih =>
    have le := tail.ends.1
    have step := M0.Runtime.Reloc.Family.Queries.Nop.consume (n := addr (limit-j+4)) (p := addr j) (d := d) (mask := mask)
      (cs := cs) r (SkipTail.bytes src cs token (by decide))
    rw [cancel4,add4] at step
    obtain ⟨v,run,kept⟩ := ih room (Nop.scratch r)
    rw [show limit-(j+4)+4 = limit-j by omega] at run
    refine ⟨v,?_,kept⟩
    have ready := SkipTail.enough (len := limit-j) (by omega) (by omega)
    rw [show 2*((stop-j)/4)+1 = (2*((stop-(j+4))/4)+1)+1+1 by omega,
      Family.run,step,Option.bind_some,Family.run,M0.Runtime.Reloc.Family.Queries.Nop.enter _ ready,Option.bind_some]
    exact run

end M0.Runtime.Reloc.Family.Queries.FindTail
