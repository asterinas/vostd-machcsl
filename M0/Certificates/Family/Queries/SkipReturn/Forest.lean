import M0.Certificates.Family.Queries.SkipEnter.Properties.Items
import M0.Certificates.Family.Queries.SkipReturn.Name
import M0.Certificates.Family.Queries.SkipReturn.Resume
import M0.Certificates.Family.Queries.SkipEnter.Validate.Start

/-! The FDT subtrees consumed by skip_current_node.
Byte structure, stack capacity and the live machine state are separate inputs. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

/-- Byte conditions for the ASCII validation path. The terminating NUL
and the actual byte length come from the FDT C-string decoder. -/
structure Label (dt : File) (mask : Mask) (j limit : Nat) (key : Fdt.Name) : Prop where
  cstr : Fdt.cstr dt (j+4) (limit-(j+4)) = some key
  ascii : ∀ i : Fin key.length, (Dtb.byte dt (j+4 + i.val)).toNat < 128
  span : mask.outside (j+4) (key.length+1)

def body (j : Nat) (key : Fdt.Name) := j+4+Fdt.align4 (key.length+1)

/-- A list of children followed by its parent's possibly
padded END_NODE. The depth budget decreases on descent only. Indices are
byte positions. Neither block counts nor intermediate states occur here. -/
inductive Forest (dt : File) (mask : Mask) (limit : Nat) :
    Nat → Nat → Nat → (enabled : Bool := false) → Prop where
  | done {j stop depth : Nat} {enabled : Bool} (tail : Tail dt mask j stop .endNode)
      (room : stop+4 ≤ limit) : Forest dt mask limit j stop depth enabled
  | node {j atPos mid stop depth : Nat} {enabled : Bool} {key : Fdt.Name} (tag : Word dt mask j 1)
      (name : Label dt mask j limit key)
      (props : SkipEnter.Properties.Items dt mask limit enabled (body j key) atPos)
      (children : Forest dt mask limit atPos mid depth enabled)
      (siblings : Forest dt mask limit (mid+4) stop (depth+1) enabled) :
      Forest dt mask limit j stop (depth+1) enabled

variable {enabled : Bool}

omit [Stack.Window] in
theorem Forest.bounds (h : Forest dt mask limit j stop depth enabled) : j ≤ stop ∧ stop+4 ≤ limit := by
  induction h with
  | done tail room => exact ⟨tail.ends.1,room⟩
  | node _ _ props _ _ a b => have h := props.bound; unfold body at h; omega

omit [Stack.Window] in
theorem Forest.first (h : Forest dt mask limit j stop depth enabled) :
    ∃ k, Word dt mask j k ∧ (k = 1 ∨ k = 2 ∨ k = 4) := by
  cases h with
  | done tail _ =>
    cases tail with
    | last word => exact ⟨2,word,by decide⟩
    | pad word _ => exact ⟨4,word,by decide⟩
  | node tag _ _ _ _ => exact ⟨1,tag,by decide⟩

def MaskLiteral (d : Data) := Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask

omit [Stack.Window] in
theorem Label.name (h : Label dt mask j limit key)
    (room : body j key + 4 ≤ limit) (size : limit ≤ dt.size) :
    SkipEnter.Name dt mask (j+4) (limit-(j+4)) key := by
  unfold body Fdt.align4 at room
  refine ⟨by omega,by omega,h.cstr,?_⟩
  intro i lo hi
  have sub := Mask.sub h.span (show i-(j+4) < key.length+1 by omega)
  rwa [Nat.add_sub_of_le lo] at sub

omit [Stack.Window] in
theorem Label.text (src : Source d dt) (ro : MaskLiteral d) (h : Label dt mask j limit key)
    (room : body j key + 4 ≤ limit) (size : limit ≤ dt.size) :
    SkipEnter.Validate.Text mask d (j+4) key.length := by
  unfold body Fdt.align4 at room
  have clear (p : Hole) (ok : p.outside (j+4) (key.length+1)) :
      p.outside (j+4) key.length := by unfold Hole.outside at *; omega
  exact ⟨by rw [src.size]; omega,by rw [src.size]; exact src.small,
    fun i hi => by rw [src.text]; exact h.ascii ⟨i,hi⟩,
    ⟨clear _ h.span.1,fun p hp => clear p (h.span.2 p hp)⟩,fun _ => ro⟩

def lower (sp : PAddr) := sp+(-80)

omit [Stack.Window] in
theorem lower_add (sp : PAddr) : lower sp + 80 = sp := by
  rw [lower,BitVec.add_assoc,show (-80 : PAddr)+80 = 0 by decide]
  exact BitVec.add_zero _

/-- A child stack frame and UTF-8 spill area. Saved slots in its caller
are above the frame and hence survive writes during the descent. -/
structure Layer (d : Data) (sp cur : PAddr) : Prop where
  frame : SkipEnter.Frame d (lower sp)
  order : SkipEnter.Order (lower sp)
  layout : Layout (lower sp) cur
  area : SkipEnter.Validate.Area d (lower sp)
  before : offset (lower sp + 72)+8 ≤ offset (sp+40)

def Space (d : Data) (sp cur : PAddr) : Nat → Prop
  | 0 => True
  | n+1 => Layer d sp cur ∧ Space d (lower sp) cur n

/-- The actual dispatch states before the first child and subsequent
siblings share a cursor. Only the latter requires the live loop constants. -/
structure At (s : Model) (sp cur : PAddr) (caller : Value) (j len : Nat)
    (first : Bool) : Prop extends SkipEnter.Parent s sp cur caller where
  pos : SkipEnter.Position s.cells cur j len
  left : s.regs.get 10 = .lit (addr len)
  ready : first = false → SkipEnter.Ready s sp cur caller

def dispatch (first : Bool) := if first then SkipEnter.inspect else afterChild

def Protects (xs ys : Cells) (sp cur : PAddr) : Prop :=
  ∀ a v, offset (sp+72)+8 ≤ offset a → Clear sp cur a → Slot xs a v → Slot ys a v

end M0.Runtime.Reloc.Family.Queries.SkipReturn
