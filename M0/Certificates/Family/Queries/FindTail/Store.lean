import M0.Certificates.Family.Queries.FindTail.Scan

/-! The reader first saves the stream at the non-padding token,
then consumes that token and writes zero to the result slot. -/
namespace M0.Runtime.Reloc.Family.Queries.FindTail
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word Tail BytesAt Writable saved storeStep addr add4 cancel4)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n out cur : PAddr} {j limit stop : Nat}

open private M0.Runtime.Reloc.Family.Queries.Nop.byteStep M0.Runtime.Reloc.Family.Queries.Nop.addStep M0.Runtime.Reloc.Family.Queries.Nop.cursor_eq from M0.Certificates.Family.Queries.Nop

private def saveCode := rv_sites% KA.snapshot [save,decrement]
private def fromSave (r : Regs) (cs : Cells) (p n : PAddr) : Regs :=
  (Nop.cursor r cs (p+4) n).regs.set 11 (.ptr p)

private theorem saveCode_eq (s : Model) : Family.step mask d save s =
    Family.sites mask d save s saveCode := by kernel_rfl

private theorem remember (frm : Frame d cur out) (ptr : r.get 9 = .lit cur) :
    Family.step mask d save (Nop.cursor r cs (p+4) n) =
      some (decrement,⟨fromSave r cs p n,saved cs cur p n⟩) := by
  rw [saveCode_eq]
  change Family.sites mask d save ⟨(Nop.cursor r cs (p+4) n).regs,cs⟩ saveCode = _
  have sub : ((Nop.cursor r cs (p+4) n).regs.get 11).add (.lit ((0xffc#12).signExtend 64)) =
      some (.ptr p) := by
    change some (Value.ptr (p+4+(-4))) = _
    rw [BitVec.add_assoc,show (4 : PAddr)+(-4) = 0 by decide,show p + (0:PAddr) = p from BitVec.add_zero p]
  have va : (fromSave r cs p n).get 9 = .lit cur := ptr
  unfold saveCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 0xffc (.ptr p) sub,
    storeStep .sd 9 11 0 (.ptr p) frm.pointer (by change ((fromSave r cs p n).get 9).add _ = _; rw [va]; rfl),
    storeStep .sd 9 10 8 (.lit n) frm.length (by change ((fromSave r cs p n).get 9).add _ = _; rw [va]; rfl)]
  rfl

private def after (r : Regs) (p n : PAddr) :=
  (r.set 10 (.lit (n+(-4)))).set 11 (.ptr (p+4))

private def decCode := rv_sites% KA.snapshot [decrement,rv_pc% KA.nodeFind [382]]
private theorem decCode_eq (s : Model) : Family.step mask d decrement s =
    Family.sites mask d decrement s decCode := by kernel_rfl

private theorem consume (pos : r.get 11 = .ptr p) (len : r.get 10 = .lit n) :
    Family.step mask d decrement ⟨r,cs⟩ = some (setPtr,⟨after r p n,cs⟩) := by
  rw [decCode_eq]
  unfold decCode
  rw [M0.Runtime.Reloc.Family.Queries.Nop.addStep 10 0xffc (.lit (n+(-4))) (by rw [len];rfl),
    M0.Runtime.Reloc.Family.Queries.Nop.addStep 11 4 (.ptr (p+4)) (by
      change (r.get 11).add _ = _; rw [pos];rfl)]
  rfl

private def ptrCode := rv_sites% KA.snapshot [setPtr,rv_pc% KA.nodeFind [385]]
private def lenCode := rv_sites% KA.snapshot [setLen,rv_pc% KA.nodeFind [97]]
private def missCode := rv_sites% KA.snapshot [miss,restore]

private theorem ptrCode_eq (s : Model) : Family.step mask d setPtr s =
    Family.sites mask d setPtr s ptrCode := by kernel_rfl

private theorem lenCode_eq (s : Model) : Family.step mask d setLen s =
    Family.sites mask d setLen s lenCode := by kernel_rfl

private theorem missCode_eq (s : Model) : Family.step mask d miss s =
    Family.sites mask d miss s missCode := by kernel_rfl

private theorem commit (frm : Frame d cur out) (ptr : r.get 9 = .lit cur)
    (result : r.get 8 = .lit out) (pos : r.get 11 = .ptr p) (len : r.get 10 = .lit n) :
    Family.run mask d setPtr ⟨r,cs⟩ 3 =
      some (restore,⟨r,(Cell.mk (offset (out+0)) 8 (.lit 0)).put (saved cs cur p n)⟩) := by
  let mid := (Cell.mk (offset (cur+0)) 8 (.ptr p)).put cs
  have one : Family.step mask d setPtr ⟨r,cs⟩ = some (setLen,⟨r,mid⟩) := by
    rw [ptrCode_eq]
    unfold ptrCode
    rw [storeStep .sd 9 11 0 (.ptr p) frm.pointer (by rw [ptr]; rfl) pos]
    rfl
  have two : Family.step mask d setLen ⟨r,mid⟩ = some (miss,⟨r,saved cs cur p n⟩) := by
    rw [lenCode_eq]
    unfold lenCode
    rw [storeStep .sd 9 10 8 (.lit n) frm.length (by rw [ptr]; rfl) len]
    rfl
  have three : Family.step mask d miss ⟨r,saved cs cur p n⟩ =
      some (restore,⟨r,(Cell.mk (offset (out+0)) 8 (.lit 0)).put (saved cs cur p n)⟩) := by
    rw [missCode_eq]
    unfold missCode
    rw [storeStep .sd 8 0 0 (.lit 0) frm.result (by rw [result]; rfl)]
    rfl
  rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some,Family.run,three,Option.bind_some,Family.run]

theorem finishAt {kind : SkipTail.Next} {padded : Bool} (frm : Frame d cur out)
    (ptr : r.get 9 = .lit cur) (ret : r.get 8 = .lit out)
    (stack : r.get 2 = s.regs.get 2) (word : r.get 14 = .lit kind.raw)
    (pos : r.get 11 = .ptr (addr stop)) (len : r.get 10 = .lit (addr (limit-stop)))
    (room : stop+4 ≤ limit) :
    ∃ t, Family.run mask d decrement ⟨r,before s.cells cur stop limit padded⟩ 4 =
        some (restore,t) ∧ Result s t cur out stop limit kind padded := by
  let a := after r (addr stop) (addr (limit-stop))
  have newPos : a.get 11 = .ptr (addr (stop+4)) := by rw [← add4]; rfl
  have newLen : a.get 10 = .lit (addr (limit-(stop+4))) := by
    change Value.lit (addr (limit-stop)+(-4)) = _
    rw [show limit-stop = limit-(stop+4)+4 by omega,cancel4]
  have rest := commit (mask := mask) (cs := before s.cells cur stop limit padded)
    (r := a) frm ptr ret newPos newLen
  rw [Family.run,consume pos len,Option.bind_some,rest]
  exact ⟨_,rfl,ptr,ret,newLen,newPos,word,rfl,stack⟩

theorem finish {kind : SkipTail.Next} (frm : Frame d cur out) (h : Input d s cur out j (limit-j))
    (kept : Kept s.regs r kind) (room : stop+4 ≤ limit) :
    ∃ t, Family.run mask d save (Nop.cursor r s.cells (addr stop+4) (addr (limit-stop))) 5 =
        some (restore,t) ∧ Result s t cur out stop limit kind := by
  have ptr := kept.2.1.trans h.ptr
  rw [Family.run,remember frm ptr,Option.bind_some]
  exact finishAt (s:=s) (kind:=kind) (padded:=true) (mask:=mask) (stop:=stop) (limit:=limit)
    (r := fromSave r s.cells (addr stop) (addr (limit-stop))) frm
    ptr (kept.1.trans h.result) kept.2.2.2 kept.2.2.1 rfl rfl room

end M0.Runtime.Reloc.Family.Queries.FindTail
