import M0.DeviceTree.Format.Subtree
import M0.Certificates.Family.Queries.SkipEnter.Function.Read
import M0.DeviceTree.Header

/-! Instantiate the linked function contract from whole-document checks.
The call site still supplies the machine state and the space available
for the actual recursive call depth. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

variable {doc : Document} {fill : Fill} {stop depth : Nat}

/-- The constructor checks from the linked RISC-V implementation. No
successful resource binding or runtime boot input is needed here. -/
theorem Valid.constructor_checks (valid : Valid dt doc fill) :
    Rust.Fdt.Accepts (Dtb.byte dt) ∧ (Rust.Fdt.word (Dtb.byte dt) 1).toNat = dt.size := by
  obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp valid.head
  simp only [guard,pure] at first
  split at first
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    have size := (headerWord dt 1).trans ok.2
    exact ⟨⟨BitVec.eq_of_toNat_eq ((headerWord dt 0).trans ok.1.2),size.symm ▸ ok.1.1⟩,size⟩
  cases first

local instance : Stack.Window := .whole

/-- Under this exact profile the mathematical walk and the compiled
skip_current_node invocation share a closing boundary. This does not
assert successful completion of the enclosing lookup. -/
theorem Valid.skip_query [Board] {img : Image} {pa ra : PAddr} {fw m top point : Nat}
    {high : Bool} {t : Cut} (valid : Valid dt doc fill)
    (selected : nodeAt dt doc mask j = some (stop,depth))
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t)
    (pc : t.pc = KA.skipNode) (ro : SkipReturn.MaskLiteral (Reloc.Args.data img dt))
    (args : SkipEnter.Function.Input t.model (SkipReturn.lower (Stack.addr top))
      (Stack.addr point) ra j doc.hdr.stop)
    (device : t.model.regs.get 11 = .lit KA.deviceTree)
    (al : top%8 = 0) (ptr : point%8 = 0)
    (room : 80*(depth+1)+192 ≤ top) (below : top+80 ≤ point) (fits : point+16 ≤ 0xce70) :
    SkipEnter.Function.Agrees dt doc.hdr.stop j stop ∧
    SkipEnter.Function.Reached i img t.model m
      (SkipReturn.lower (Stack.addr top)) (Stack.addr point) ra doc.hdr.stop stop := by
  obtain ⟨_,node⟩ := valid.tree selected
  obtain ⟨cap,scratch⟩ := SkipEnter.Properties.argsCapacity img dt al ptr room below fits
  have limit := (Limits.of_header valid.head).inside
  have size : dt.size < 2^32 := by
    rw [←valid.constructor_checks.2]
    exact BitVec.isLt _
  exact ⟨node.walk,SkipEnter.Function.query i geom ok mapped pre pc ro (by omega)
    limit (by omega) cap args node (fun _ => ⟨device,scratch⟩)⟩

end M0.Runtime.Fdt.Format
