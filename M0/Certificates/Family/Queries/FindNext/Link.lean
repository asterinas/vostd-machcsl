import M0.Certificates.Family.Queries.FindNext.Proof

/-! Compose skipped subtrees and the next find_node comparison at the boot-argument call site. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable storeStep)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable {mask : Mask} {d : Data} {dt : File}
  {s t u v : Model} {xs ys zs : Cells} {sp cur out p pc pf npc a : PAddr} {r : Regs}
  {j k len stop limit n m : Nat} {key : Fdt.Name} {x y z : Value}

open SkipReturn (At Saved Layout MaskLiteral Space Forest dispatch Caller)

variable {initial : Bool} {depth : Nat} {c : Caller} {caller : Value} {target : Key}
  {img : Image} {entry : Cut}

section
local instance : Stack.Window := .whole

/-- The name mismatch and the complete skip are connected by a function
contract. Decoding the bytes supplies every descendant and property
loop, and checks the closing position against the abstract tree walk. -/
theorem Called.fromBytes [Board] {pa : PAddr} {fw top point : Nat} {high : Bool}
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (searchData img dt) (Reloc.Args.start dt) m = some entry)
    (pc : entry.pc = KA.skipNode)
    (h : Called (searchData img dt) entry.model (SkipReturn.lower (Stack.addr top))
      (Stack.addr point) out target j limit)
    (ro : MaskLiteral (searchData img dt)) (small : dt.size < 2^64)
    (size : limit ≤ dt.size) (signed : limit < 2^63)
    (parsed : SkipEnter.Function.Tree.decode dt mask limit j true = some (stop,depth))
    (al : top%8 = 0) (ptr : point%8 = 0)
    (room : 80*(depth+1)+192 ≤ top) (below : top+80 ≤ point) (fits : point+16 ≤ 0xce70) :
    SkipEnter.Function.Agrees dt limit j stop ∧
      SkipEnter.Function.Reached i img entry.model m (SkipReturn.lower (Stack.addr top)) (Stack.addr point)
        FindTail.miss limit stop :=
  SkipEnter.Function.fromBytes i geom ok mapped (Lower.advance pre) pc ro small size signed h.entry h.device parsed
    al ptr room below fits
end

end M0.Runtime.Reloc.Family.Queries.FindNext
