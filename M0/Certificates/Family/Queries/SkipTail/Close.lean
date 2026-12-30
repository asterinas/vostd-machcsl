import M0.Certificates.Family.Queries.SkipTail.Store

/-! The closing check consumes the token and writes its decoded value at
sp+8. BEGIN_NODE goes to the diagnostic even though it is a valid sibling
before entering the padding loop. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipTail
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep M0.Runtime.Reloc.Family.Queries.Nop.addStep M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq from M0.Certificates.Family.Queries.Nop

private def decoded (r : Regs) (v raw : PAddr) : Regs :=
  let a := (((r.set 12 (.lit 0)).set 13 (.lit v)).set 14 (.lit 0)).set 15 (.lit 0)
  let b := ((a.set 16 (.lit 0)).set 17 (.lit raw)).set 16 (.lit raw)
  let c := ((b.set 17 (.lit 65536)).set 14 (.lit 0)).set 17 (.lit 65280)
  let d := ((c.set 14 (.lit 0)).set 15 (.lit 0)).set 13 (.lit v)
  let e := ((d.set 14 (.lit raw)).set 12 (.lit 0)).set 16 (.lit 0)
  (((e.set 12 (.lit v)).set 16 (.lit 0)).set 12 (.lit v)).set 12 (.lit v)

private def commit := rv_pc% KA.skipNode [182]
private def commitCode := rv_sites% KA.snapshot [commit,restore]

def written (cs : Cells) (sp cur p n v : PAddr) : Cells :=
  (Cell.mk (offset (sp+8)) 4 (.lit v)).put (saved cs cur p n)

private theorem commitRun (kind : Next) (r : Regs) (frm : Frame d sp cur)
    (stack : r.get 2 = .lit sp) (cursor : r.get 8 = .lit cur)
    (left : r.get 10 = .lit n) (ptrIn : r.get 11 = .ptr p) :
    ∃ t, Family.sites mask d commit ⟨decoded r
          (addr kind.tag) kind.raw,cs⟩ commitCode =
        some (kind.pc,Model.mk t (written cs sp cur (p+4) (n+(-4)) (addr kind.tag))) ∧
      t.get 2 = .lit sp ∧ t.get 8 = .lit cur ∧
      t.get 10 = .lit (n+(-4)) ∧ t.get 11 = .ptr (p+4) ∧
      t.get 12 = .lit (addr kind.tag) ∧ t.get 13 = .lit 0x02000000 ∧ t.get 14 = .lit kind.raw := by
  let q := decoded r (addr kind.tag) kind.raw
  let t := ((q.set 10 (.lit (n+(-4)))).set 11 (.ptr (p+4))).set 13 (.lit 0x02000000)
  have base : t.get 2 = .lit sp := stack
  have ptr : t.get 8 = .lit cur := cursor
  have reg10 : t.get 10 = .lit (n+(-4)) := rfl
  have reg11 : t.get 11 = .ptr (p+4) := rfl
  have reg12 : t.get 12 = .lit (addr kind.tag) := rfl
  refine ⟨t,?_,base,ptr,reg10,reg11,reg12,rfl,rfl⟩
  unfold commitCode
  have dec : (q.get 10).add (.lit (-4)) = some (.lit (n+(-4))) := by
    change (r.get 10).add _ = _
    rw [left]; rfl
  have inc : ((q.set 10 (.lit (n+(-4)))).get 11).add (.lit 4) = some (.ptr (p+4)) := by
    change (r.get 11).add _ = _
    rw [ptrIn]; rfl
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 10 0xffc (.lit (n+(-4))) dec,
    M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 4 (.ptr (p+4)) inc]
  let finishCode := rv_sites% KA.snapshot [rv_pc% KA.skipNode [185],restore]
  change Family.sites mask d (rv_pc% KA.skipNode [185]) ⟨t,cs⟩ finishCode = _
  unfold finishCode
  rw [storeStep .sd 8 11 0 (.ptr (p+4)) frm.pointer (by rw [ptr]; rfl) reg11,
    storeStep .sd 8 10 8 (.lit (n+(-4))) frm.length (by rw [ptr]; rfl) reg10,
    storeStep .sw 2 12 8 (.lit (addr kind.tag)) frm.tag (by rw [base]; rfl) reg12]
  cases kind <;> rfl

private def closeCode := rv_sites% KA.snapshot [close,restore]

private theorem close_eq (s : Model) : Family.step mask d close s =
    Family.sites mask d close s closeCode := by kernel_rfl

private theorem update {i : Site} {tail : List Site} {pc : PAddr} {r : Regs}
    (rd : BitVec 5) (v : PAddr)
    (hp : pc = i.pc := by kernel_rfl)
    (free : permits mask ⟨r,cs⟩ i.act = true := by kernel_rfl)
    (go : act d i.pc (i.row.npc i.pc) ⟨r,cs⟩ i.act =
      some (i.row.npc i.pc,⟨r.set rd (.lit v),cs⟩) := by kernel_rfl) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd (.lit v),cs⟩ tail := by
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,go,Option.bind_some]

theorem finishAt (kind : Next) (r : Regs) (frm : Frame d sp cur)
    (stack : r.get 2 = .lit sp) (cursor : r.get 8 = .lit cur)
    (left : r.get 10 = .lit (addr len)) (ptr : r.get 11 = .ptr (addr j))
    (room : 4 ≤ len) (h : BytesAt mask d cs (addr j) (addr kind.tag)) :
    ∃ t, Family.step mask d close ⟨r,cs⟩ = some (kind.pc,t) ∧
      Result t sp cur j (len-4) kind ∧
      t.cells = written cs sp cur (addr (j+4)) (addr (len-4)) (addr kind.tag) := by
  obtain ⟨out,run,a,b,c,e,f,g,y⟩ := commitRun (mask := mask) (cs := cs)
    (p := addr j) (n := addr len) kind r frm stack cursor left ptr
  have adv : addr (j+4) = addr j + 4 := by rw [addr,BitVec.ofNat_add]; rfl
  have dec : addr (len-4) = addr len + (-4) := by
    have eq := congrArg addr (Nat.sub_add_cancel room)
    rw [show addr (len-4+4) = addr (len-4)+4 by rw [addr,BitVec.ofNat_add]; rfl] at eq
    rw [← eq,BitVec.add_assoc,show (4 : PAddr)+(-4) = 0 by decide]
    exact (BitVec.add_zero _).symm
  refine ⟨⟨out,written cs sp cur (addr j+4) (addr len+(-4)) (addr kind.tag)⟩,?_,
    ⟨a,b,by rw [dec]; exact c,by rw [adv]; exact e,f,g,y⟩,by rw [dec,adv]⟩
  rw [close_eq]
  unfold closeCode
  let a := r.set 12 (.lit 0)
  let b := a.set 13 (.lit (addr kind.tag))
  let c := b.set 14 (.lit 0)
  rw [M0.Runtime.Reloc.Family.Queries.Nop.byteStep .lbu 12 2 (.lit 0) h.2.1 ptr,
    M0.Runtime.Reloc.Family.Queries.Nop.byteStep (r := a) .lb 13 3 (.lit (addr kind.tag)) h.2.2.1 ptr,
    M0.Runtime.Reloc.Family.Queries.Nop.byteStep (r := b) .lbu 14 1 (.lit 0) h.1 ptr,
    M0.Runtime.Reloc.Family.Queries.Nop.byteStep (r := c) .lbu 15 0 (.lit 0) h.2.2.2 ptr]
  unfold c b a
  cases kind
  · rw [update 16 0,update 17 0x01000000,update 16 0x01000000,update 17 65536,
      update 14 0,update 17 65280,update 14 0,update 15 0,update 13 1,
      update 14 0x01000000,update 12 0,update 16 0,update 12 1,update 16 0,
      update 12 1,update 12 1]
    exact run
  · rw [update 16 0,update 17 0x02000000,update 16 0x02000000,update 17 65536,
      update 14 0,update 17 65280,update 14 0,update 15 0,update 13 2,
      update 14 0x02000000,update 12 0,update 16 0,update 12 2,update 16 0,
      update 12 2,update 12 2]
    exact run

theorem finish (kind : Next) (r : Regs) (frm : Frame d sp cur)
    (stack : r.get 2 = .lit sp) (cursor : r.get 8 = .lit cur)
    (room : 4 ≤ len) (h : BytesAt mask d cs (addr j) (addr kind.tag)) :
    ∃ t, Family.step mask d close (Nop.cursor r cs (addr j) (addr len)) = some (kind.pc,t) ∧
      Result t sp cur j (len-4) kind ∧
      t.cells = written cs sp cur (addr (j+4)) (addr (len-4)) (addr kind.tag) :=
  finishAt kind (Nop.cursor r cs (addr j) (addr len)).regs frm stack cursor rfl rfl room h

end M0.Runtime.Reloc.Family.Queries.SkipTail
