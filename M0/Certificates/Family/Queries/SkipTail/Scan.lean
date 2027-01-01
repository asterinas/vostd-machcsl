import M0.Certificates.Family.Queries.SkipTail.Stable
import M0.Certificates.Family.Queries.SkipTail.Read

/-! skip_current_node uses a separate loop from find_node. In this
loop the register length includes the previous token. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep M0.Runtime.Reloc.Family.Queries.Nop.addStep M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq from M0.Certificates.Family.Queries.Nop



def Kept (r t : Regs) := t.get 2 = r.get 2 ∧ t.get 8 = r.get 8 ∧ High r t

private def assembled (r : Regs) (cs : Cells) (p n v raw : PAddr) : Regs :=
  let a := ((((Nop.cursor r cs p n).regs.set 14 (.lit 0)).set 15 (.lit 0)).set 16 (.lit v)).set 17 (.lit 0)
  let b := ((a.set 14 (.lit 0)).set 15 (.lit 0)).set 16 (.lit raw)
  ((b.set 14 (.lit 0)).set 15 (.lit raw)).set 14 (.lit raw)

private def endPC := rv_pc% KA.skipNode [156]
private def tailCode := rv_sites% Blocks.extraSnapshot [endPC,save]

private theorem advance (r : Regs) {t : Nat} (tag : t = 1 ∨ t = 2 ∨ t = 4) :
    ∃ u, Family.sites mask d endPC ⟨assembled r cs p n (addr t) (addr (t*2^24)),cs⟩ tailCode =
      some (if t = 4 then again else save,Nop.cursor u cs (p+4) (n+(-4))) ∧ Kept r u := by
  let out := ((assembled r cs p n (addr t) (addr (t*2^24))).set 11 (.ptr (p+4))).set 10 (.lit (n+(-4)))
  have eq : Nop.cursor out cs (p+4) (n+(-4)) = ⟨out,cs⟩ :=
    M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq (Model.mk out cs) rfl rfl rfl rfl
  refine ⟨out,?_,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  unfold tailCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 4 (.ptr (p+4)),M0.Runtime.Reloc.Family.Queries.Nop.addStep 10 0xffc (.lit (n+(-4))),eq]
  rcases tag with rfl|rfl|rfl <;> rfl

private def scanCode := rv_sites% Blocks.extraSnapshot [scan,save]

theorem consume (r : Regs) {t : Nat} (tag : t = 1 ∨ t = 2 ∨ t = 4)
    (h : BytesAt mask d cs p (addr t)) :
    ∃ u, Family.step mask d scan (Nop.cursor r cs p n) =
      some (if t = 4 then again else save,Nop.cursor u cs (p+4) (n+(-4))) ∧ Kept r u := by
  change ∃ u, Family.sites mask d scan ⟨(Nop.cursor r cs p n).regs,cs⟩ scanCode = _ ∧ _
  unfold scanCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 14 1 (.lit 0) h.1,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 15 2 (.lit 0) h.2.1,
    M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lb 16 3 (.lit (addr t)) h.2.2.1,M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 17 0 (.lit 0) h.2.2.2]
  have proof := advance (p := p) (n := n) (cs := cs) (mask := mask) (d := d) r tag
  rcases tag with rfl|rfl|rfl <;> exact proof

theorem repeatTest (r : Regs) (ok : bcond .BGE 7 n = false) :
    Family.step mask d again (Nop.cursor r cs p n) = some (scan,Nop.cursor r cs p n) := by
  change some ((if bcond .BGE 7 n then again+270 else scan),Nop.cursor r cs p n) = _
  rw [ok]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipTail
