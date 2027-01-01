import M0.Certificates.Family.Queries.SkipEnter.Stack.Root
import M0.Certificates.Family.Queries.SkipReturn.Decode
import M0.Certificates.Family.Queries.SkipReturn.Protect

/-! A complete invocation of skip_current_node on an ASCII node. Descendants may have arbitrary arity,
labels and trailing FDT_NOPs. The siblings following this subtree need
no decoding. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word)
open SkipReturn (MaskLiteral Label Forest At Saved Protects body)

set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File} {s : Model} {sp cur : PAddr}
  {caller : Value} {c : SkipReturn.Caller} {j limit mid depth : Nat} {key : Fdt.Name}

namespace Function

variable {ra : PAddr}

/-- Shape and closing offset of precisely one node. -/
structure Tree (dt : File) (mask : Mask) (limit j stop depth : Nat) (key : Fdt.Name)
    (enabled : Bool := false) : Prop where
  tag : Word dt mask j 1
  name : Label dt mask j limit key
  contents : ∃ atPos, Properties.Items dt mask limit enabled (body j key) atPos ∧
    Forest dt mask limit atPos stop depth enabled

/-- The input position is the function's actual cursor. All node names,
property locations, child counts and stack depth come from the bytes. -/
def Tree.decode (dt : File) (mask : Mask) (limit j : Nat) (enabled : Bool := false) :
    Option (Nat × Nat) :=
  if Fdt.word dt j = 1 then do
    let (_,atPos) ← Forest.readHead dt mask limit ((limit-j)/4) j enabled
    Forest.decode dt mask limit atPos enabled
  else none

omit [Stack.Window] in
theorem Tree.ofBytes {enabled : Bool} (size : limit ≤ dt.size)
    (parsed : Tree.decode dt mask limit j enabled = some (mid,depth)) :
    ∃ key, Tree dt mask limit j mid depth key enabled := by
  unfold Tree.decode at parsed
  split at parsed
  · rename_i tag
    obtain ⟨⟨key,atPos⟩,header,children⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨word,name,props⟩ := Forest.readHead_ok size tag header
    exact ⟨key,word,name,atPos,props,Forest.ofBytes size children⟩
  cases parsed

def callerOf (s : Model) (ra : PAddr) : SkipReturn.Caller :=
  ⟨ra,s.regs.get 8,s.regs.get 9,s.regs.get 18,s.regs.get 19⟩

/-- The caller supplies only the shared cursor, the incoming stack
pointer and a return address. All other registers are arbitrary. -/
structure Input (s : Model) (sp cur ra : PAddr) (j limit : Nat) : Prop where
  stack : s.regs.get 2 = .lit (sp+80)
  cursor : s.regs.get 10 = .lit cur
  ret : s.regs.get 1 = .lit ra
  pos : Position s.cells cur j (limit-j)

structure Capacity (d : Data) (sp cur : PAddr) (depth : Nat) : Prop extends
    StackReady d sp cur depth where
  prologue : Frame d sp
  area : Validate.Area d sp

structure Result (s t : Model) (sp cur ra : PAddr) (limit stop : Nat) : Prop where
  out : SkipReturn.Output t sp cur (callerOf s ra) (stop+4) (limit-stop-4)
  kept : Protects s.cells t.cells sp cur
  high : High s.regs t.regs

/-- A caller's recursive depth allowance is reduced by one when the
child allocates its frame. -/
theorem Capacity.child (h : StackReady d sp cur (depth+1)) :
    Capacity d (SkipReturn.lower sp) cur depth := by
  have space := h.space
  rw [SkipReturn.Space] at space
  obtain ⟨layer,rest⟩ := space
  exact ⟨⟨layer.frameAt h.frame,layer.layout,layer.order,rest⟩,layer.frame,layer.area⟩

end Function

end M0.Runtime.Reloc.Family.Queries.SkipEnter
