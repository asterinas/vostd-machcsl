import M0.DeviceTree.Node.Item

/-! ABI and stack layout for `Children::next`. The cursor starts with
the current structure-block slice. The iterator's stop flag lives at +72.
The empty result only writes the first word of the output record. -/

namespace M0.Runtime.Iterator
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites read_write read_away)
open M0.Runtime.Node.Property (Slice Reader address token available available_eq loadSlot)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable [win : Stack.Window]
variable {r u : RegMap} {st : Bytes} {m : Memory} {pa : PAddr} {dt : File}
  {sp out cursor j tok : Nat}

structure Layout (sp out cursor : Nat) : Prop where
  aligned : sp % 8 = 0
  dest : out % 8 = 0
  source : cursor % 8 = 0
  low : 64 ≤ sp
  beforeOut : sp ≤ out
  beforeCursor : sp ≤ cursor
  outFits : out + 8 ≤ Stack.size
  fits : cursor + 80 ≤ Stack.size
  separate : out + 8 ≤ cursor ∨ cursor + 80 ≤ out

structure Call (r : RegMap) (sp out cursor : Nat) : Prop where
  stack : r.get 2 = addr sp
  buf : r.get 10 = addr out
  slice : r.get 11 = addr cursor
  even : (r.get 1).toNat % 2 = 0

/-- The actual spill area. Bytes below the lowest store are untouched. -/
def spill (r : RegMap) (st : Bytes) (sp : Nat) :=
  write (Node.Property.stack r st (sp-64)) (sp-64+24) 8 (r.get 19)

theorem spillSlice (layout : Layout sp out cursor) (s : Slice st cursor pa dt j) (r : RegMap) :
    Slice (spill r st sp) cursor pa dt j := by
  have := layout.beforeCursor
  have := layout.low
  constructor <;> simp (disch := omega) only [spill,Node.Property.stack,read_away,s.ptr,s.len]

theorem spillActive (layout : Layout sp out cursor) (r : RegMap) (st : Bytes) :
    spill r st sp (cursor+72) = st (cursor+72) := by
  have := layout.beforeCursor
  have := layout.low
  unfold spill Node.Property.stack
  repeat' rw [write,ite_eq_right (by omega)]

theorem flagSlot (layout : Layout sp out cursor) :
    let a := cursor+72
    legal (addr a) 1 localBank = true ∧
    (Span.mk base Stack.size (fun _ => 0)).covers (physical (addr a)) 1 = true ∧
    (Span.mk base Stack.size (fun _ => 0)).offset (physical (addr a)) = a := by
  have al := layout.source
  have hi := layout.fits
  obtain ⟨l,c,e⟩ := Stack.slot (cursor+72) (by omega) (by omega)
  simp only [legal,Span.covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,RamBank.contains] at l c ⊢
  exact ⟨⟨⟨⟨l.1.1.1,by omega⟩,by omega⟩,l.2.1,by omega⟩,⟨c.1,by omega⟩,e⟩

theorem flagByte (c : Context) (layout : Layout sp out cursor)
    (active : st (cursor+72) = 0) (m : Memory) :
    ByteAt c.bank st m (addr (cursor+72)) 0 := by
  obtain ⟨l,co,e⟩ := flagSlot layout
  let s := (⟨base,Stack.size,st⟩ : Span)
  change s.covers (physical (addr (cursor+72))) 1 = true at co
  change s.offset (physical (addr (cursor+72))) = cursor+72 at e
  refine ⟨c.legal l, ?_⟩
  change access _ _ _ (s::m) = _
  rw [access,ite_eq_left co,Span.read,e]
  simp only [s,Early.read,Nat.add_zero,active]
  rfl

end M0.Runtime.Iterator
