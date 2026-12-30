import M0.Runtime.Kspace.Table.Replenish.Cycle.Installed

/-! A prefix of the upper half contains up to 256 nonleaf pointers.
The complete constructor fills all 256 slots. Decoding slot 256+j identifies the j-th owned
child, with no aliasing between pages or with the root itself. -/
namespace M0.Runtime.Kspace.Table.Replenish.Cycle
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer.Pools (View)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {root : PAddr} {r : FreeRAM} {out : Output}
    {i : Nat} {f : Bytes} {inv : Cached.Inventory} {y : View} {history : Refill.History}

/-- Child allocation order, as opposed to the stack order used for ownership. -/
def Output.children (out : Output) := out.cache.used.reverse

structure RootPage (b : BootConfig) (root : PAddr) (r : FreeRAM) (out : Output) (count : Nat := 256) : Prop where
  size : out.children.length = count
  entries : out.page = Loop.fill (fun _ => 0) 256 out.children
  pages : Children b root (r.takeRange root 4096) out.children

theorem Installed.highHalf {stop : Nat} (h : Installed b root 256 (fun _ => 0) inv out stop)
    (empty : inv.used = []) (pool : inv.pool = r.takeRange root 4096) :
    RootPage b root r out (stop - 256) := by
  obtain ⟨xs,len,wrote,held,children⟩ := h
  have same : out.children = xs := by
    rw [Output.children,held,empty,List.append_nil,List.reverse_reverse]
  rw [pool] at children
  constructor <;> rw [same] <;> assumption

namespace RootPage

variable {count : Nat} (h : RootPage b root r out count)

def child (h : RootPage b root r out count) (j : Fin count) : PAddr :=
  out.children[j.val]'(by rw [h.size]; exact j.isLt)

include h

theorem lookup (j : Fin count) : out.children[j.val]? = some (h.child j) := by
  exact List.getElem?_eq_getElem (by rw [h.size]; exact j.isLt)

theorem member (j : Fin count) : h.child j ∈ out.children := List.getElem_mem _

theorem unique : Function.Injective h.child := by
  intro i j eq
  apply Fin.ext
  exact h.pages.nodup.getElem_inj.mp eq

theorem separate (j : Fin count) : apart root 4096 (h.child j) 4096 :=
  (beforeTake (h.pages.page _ (h.member j)).1.2.2).2

theorem fits (j : Fin count) : Encode.Fits (h.child j) := h.pages.fits (h.member j)

theorem low {j : Nat} (bound : j < 256) : Enter.selected out.page j = 0 := by
  rw [h.entries,Loop.untouched (.inl bound)]

theorem high (j : Fin count) :
    Enter.selected out.page (256+j.val) = kPtr ((h.child j >>> 12).setWidth 44) := by
  rw [h.entries]
  exact Loop.pointer (h.lookup j) (h.fits j)

theorem decode (j : Fin count) :
    ((Enter.selected out.page (256+j.val)) <<< 2) &&& Setup.ppnMask = h.child j := by
  rw [h.entries]
  exact Loop.decode (h.lookup j) (h.fits j)

theorem unused {j : Nat} (bound : 256 + count ≤ j) :
    Enter.selected out.page j = 0 := by
  rw [h.entries,Loop.untouched (.inr (by rw [h.size]; exact bound))]

theorem validRange {j : Nat} :
    Enter.selected out.page j &&& 1 = 1 ↔ 256 ≤ j ∧ j < 256 + count := by
  by_cases hi : 256 ≤ j ∧ j < 256 + count
  · let k : Fin count := ⟨j-256,by omega⟩
    have idx : 256+k.val = j := by dsimp [k]; omega
    rw [iff_true_intro hi,iff_true,h.entries,← idx]
    exact Loop.valid (h.lookup k) (h.fits k)
  have zero : Enter.selected out.page j = 0 := by
    by_cases small : j < 256
    · exact h.low small
    exact h.unused (by omega)
  rw [zero,iff_false_intro hi]
  decide

omit h in
theorem valid (page : RootPage b root r out) {j : Nat} (bound : j < 512) :
    Enter.selected out.page j &&& 1 = 1 ↔ 256 ≤ j := by
  rw [page.validRange,and_iff_left bound]

end RootPage

/-- Only the last, possibly partial batch can leave unused entries.
The history is charged in whole blocks, including any such entries. -/
theorem totals (hi : i < 512) (f : Bytes) (inv : Cached.Inventory)
    (y : View) (history : Refill.History) :
    (output i f inv y history).cache.pending.length + (512 - i) = 8 * rounds i ∧
    (output i f inv y history).history.bytes = history.bytes + 32768 * rounds i := by
  generalize eq : rounds i = k
  induction k generalizing i f inv y history with
  | zero => unfold rounds at eq; omega
  | succ k ih =>
    rcases Nat.lt_or_ge (i+8) 512 with more | stop
    · rw [output_more more]
      have fewer : rounds (i+8) = k := Nat.succ.inj ((rounds_more more).symm.trans eq)
      obtain ⟨count,bytes⟩ := ih more (Cached.filled f i (selected y)) (drained inv y)
        (after y) (history.take (selected y) 3) fewer
      have step : (history.take (selected y) 3).bytes = history.bytes + 32768 := rfl
      omega
    have one := rounds_last hi stop
    rw [output_last hi stop]
    dsimp only [last]
    rw [Cached.unusedSlots,List.length_drop,Cached.length,
      show (history.take (selected y) 3).bytes = history.bytes + 32768 from rfl]
    omega

end M0.Runtime.Kspace.Table.Replenish.Cycle
