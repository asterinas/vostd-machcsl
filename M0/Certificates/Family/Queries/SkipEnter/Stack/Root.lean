import M0.Certificates.Family.Queries.SkipEnter.Stack.Layers

/-! A caller with the stream above the current frame can discharge the
entire stack side of the child traversal at once. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL M0.Early M0.Bare M0.Mapped
open SkipTail (Writable addr)
open SkipReturn (Clear Layer Space lower)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

variable {d : Data} {top point depth k : Nat} {sp cur : PAddr}

structure StackReady [Stack.Window] (d : Data) (sp cur : PAddr) (depth : Nat) : Prop where
  frame : SkipTail.Frame d sp cur
  layout : SkipReturn.Layout sp cur
  order : Order sp
  space : Space d sp cur depth

theorem Bounds.ready [Stack.Window] (h : Bounds d top point depth) (below : top+80 ≤ point)
    (writes : ∀ i, top+8 ≤ i → i < top+16 ∨ point ≤ i ∧ i < point+16 → d.writable i = true) :
    StackReady d (Stack.addr top) (Stack.addr point) depth := by
  have endPos := h.fits
  have al := h.align
  have ptr := h.aligned
  have slots := offsets (top := top) al (by omega)
  refine ⟨⟨?_,?_,?_⟩,slots.layout ptr endPos below,slots.order,h.space⟩
  · exact SkipEnter.writable point 0 ptr (by omega) (fun i lo hi => writes i (by omega) (by omega))
  · exact SkipEnter.writable point 8 (by omega) endPos (fun i lo hi => writes i (by omega) (by omega))
  exact narrow (SkipEnter.writable top 8 (by omega) (by omega) (fun i lo hi => writes i lo (.inl hi)))

section
local instance stackForArgs : Stack.Window := .whole

/-- The argument parser permits all writes below 0xce70. Its upper
writable span is unnecessary for these calls. -/
theorem argsReady (img : Image) (dt : File) (al : top%8 = 0) (ptr : point%8 = 0)
    (room : 80*depth+96 ≤ top) (below : top+80 ≤ point) (fits : point+16 ≤ 0xce70) :
    StackReady (Reloc.Args.data img dt) (Stack.addr top) (Stack.addr point) depth := by
  have hi : 0xce70 ≤ Stack.size := by decide +kernel
  have allowed (i : Nat) (bound : i < 0xce70) : (Reloc.Args.data img dt).writable i = true := by
    simp only [Reloc.Args.data,Reloc.Args.writable,decide_eq_true bound,Bool.true_or]
  have bounds : Bounds (Reloc.Args.data img dt) top point depth :=
    ⟨al,ptr,room,by omega,by omega,by omega,fun i _ lt => allowed i (by omega)⟩
  exact bounds.ready below (fun i _ lt => allowed i (by omega))

end

end M0.Runtime.Reloc.Family.Queries.SkipEnter
