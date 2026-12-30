import M0.Certificates.Family.Queries.SkipEnter.Function.Link
import M0.Certificates.Family.Queries.SkipReturn.Walk

/-! One byte decoder supplies the closing position to both the executable
argument reader and the abstract FDT walk. There are no intermediate
cuts, branch decisions or instruction counts inside the subtree. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Function
open MachCSL M0.Early M0.Bare M0.Mapped
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable {dt : File} {j limit mid depth : Nat} {mask : Mask}

/-- Every successful walk at the opening token resumes just after
the matching END_NODE with exactly the enclosing node stack. -/
def Agrees (dt : File) (limit j mid : Nat) : Prop :=
  ∀ (hdr : Fdt.Header) (stack : List Fdt.Node) (state : Fdt.PartialTree)
    (fuel : Nat) (result : Fdt.Tree), hdr.stop = limit → j % 4 = 0 →
    Fdt.walk dt hdr j stack state fuel = some result →
    (mid+4) % 4 = 0 ∧ ∃ nextState left, left < fuel ∧
      Fdt.walk dt hdr (mid+4) stack nextState left = some result

theorem Tree.walk {key : Fdt.Name} {enabled : Bool}
    (tree : Tree dt mask limit j mid depth key enabled) : Agrees dt limit j mid := by
  intro hdr stack state fuel result endAt aligned ok
  subst limit
  obtain ⟨tag,name,_,props,children⟩ := tree
  obtain ⟨alignment,child,n,less,path⟩ := SkipReturn.enterWalk tag name props children aligned ok
  obtain ⟨alignedEnd,t,k,bound,rest⟩ := children.walk alignment path
  exact ⟨alignedEnd,t,k,by omega,rest⟩

local instance : Stack.Window := .whole

/-- Entry contract for a boot-argument call that can traverse properties.
The caller only supplies the live ABI, stack bounds and a byte decode.
In particular no property count, sibling count or replay budget is needed. -/
theorem fromBytes [Board] {img : Image} {pa ra : PAddr} {fw m top point : Nat}
    {high : Bool} {t : Cut}
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pre : Cut.advance (Reloc.Args.data img dt) (Reloc.Args.start dt) m = some t)
    (pc : t.pc = KA.skipNode) (ro : SkipReturn.MaskLiteral (Reloc.Args.data img dt))
    (small : dt.size < 2^64) (size : limit ≤ dt.size) (signed : limit < 2^63)
    (args : Input t.model (SkipReturn.lower (Stack.addr top)) (Stack.addr point) ra j limit)
    (device : t.model.regs.get 11 = .lit KA.deviceTree)
    (parsed : Tree.decode dt mask limit j true = some (mid,depth))
    (al : top%8 = 0) (ptr : point%8 = 0)
    (room : 80*(depth+1)+192 ≤ top) (below : top+80 ≤ point) (fits : point+16 ≤ 0xce70) :
    Agrees dt limit j mid ∧
    Reached i img t.model m (SkipReturn.lower (Stack.addr top)) (Stack.addr point) ra limit mid := by
  obtain ⟨_,node⟩ := Tree.ofBytes size parsed
  obtain ⟨cap,scratch⟩ := Properties.argsCapacity img dt al ptr room below fits
  exact ⟨node.walk,query i geom ok mapped pre pc ro small size signed cap args node
    (fun _ => ⟨device,scratch⟩)⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Function
