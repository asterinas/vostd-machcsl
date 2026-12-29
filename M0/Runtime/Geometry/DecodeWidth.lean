import M0.Runtime.Geometry.DecodeNarrow

/-! The common field contract for the two linked readers. Their raw
return registers need not match. The caller narrows the one-cell
return before storing either the address or the length. -/
variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.Geometry.BigEndian M0.Runtime.Allocation
open Fdt (Cells Widths)

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

structure ReadField (w : Cells) (f : Field) (dt : File) (j : Nat)
    (r : RegMap) (m : Memory) (ptr : PAddr) (t : State) : Prop where
  some : t.regs.get 10 = 1
  result : (clean w (t.regs.get 11)).toNat = Fdt.be dt j w.bytes
  saved : snapshot t.regs = snapshot r
  updated : Cursor t.mem (ptr + BitVec.ofNat 64 w.bytes) f.rest
  writes : Writes m t.mem pos 16

theorem readField {b : BootConfig} {dt : File} {r : RegMap} {m : Memory}
    (p : Plan b allowHigh) (w : Cells) (f : Field) (j : Nat)
    (arg : r.get 10 = cursor) (link : r.get 1 = f.returnPC w)
    (c : Cursor m (Rust.linearVA b.dtb + BitVec.ofNat 64 j) (f.total w))
    (hr : b.ram.contains b.dtb dt.size) (mapped : b.dtb.toNat + dt.size ≤ 2^39)
    (sep : View.separated m) (has : View.hasSpan m (blob b.dtb dt))
    (endp : j+w.bytes ≤ dt.size) :
    ∃ t, program.run b.ram (reader w) ⟨r,m⟩ 2 = some (f.returnPC w,t) ∧
      ReadField w f dt j r m (Rust.linearVA b.dtb + BitVec.ofNat 64 j) t := by
  cases w with
  | one =>
    have bytes := quartetFile hr mapped sep has j endp
    have exec := Narrow.run p f arg link c bytes
    have rest : f.total .one - 4 = f.rest := by rcases f with ⟨(_|_)⟩ | _ <;> rfl
    have updated := c.after 4
    rw [rest] at updated
    refine ⟨_,exec,rfl,?_,rfl,updated,effect _ _ _⟩
    change (zero32 (Four.fromFile dt j).raw).toNat = _
    rw [Four.decoded,Four.file]; rfl
  | two =>
    obtain ⟨t,exec,d⟩ := run p f arg link c (octetsFile hr mapped sep has j endp)
    have rest : f.len - 8 = f.rest := by rcases f with ⟨(_|_)⟩ | _ <;> rfl
    have updated := d.updated
    rw [rest] at updated
    refine ⟨_,exec,d.some,?_,d.saved,updated,d.writes⟩
    change (t.regs.get 11).toNat = _
    rw [d.result,Eight.file]; rfl

end M0.Runtime.Geometry.Decode
