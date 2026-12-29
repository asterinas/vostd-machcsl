import M0.Runtime.FrameAllocator.Lists.Stored
import M0.Runtime.FrameAllocator.PushFront.Layout

/-! Transport a list through unrelated stores. Insertion can change
the old head's predecessor, so the node lemma takes that field
separately. All other nodes retain both pointers. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {b : BootConfig} {m n : Memory} {model : Model} {k : Nat}
    {prev id a target : PAddr} {xs : List PAddr}

def Copy (b : BootConfig) (m n : Memory) (a : PAddr) : Prop :=
  ∀ {j x}, Word m (Slot.pa b a j) 8 x → j < 8 → Word n (Slot.pa b a j) 8 x

theorem Node.change {v : PAddr} (h : Node b m k id a prev target)
    (second : Word n (Slot.pa b a 1) 8 v)
    (keep : ∀ {j x}, Word m (Slot.pa b a j) 8 x → j < 8 → j ≠ 1 →
      Word n (Slot.pa b a j) 8 x) : Node b n k id a v target :=
  ⟨h.frame,h.aligned,keep h.first (by decide) (by decide),second,
    keep h.order (by decide) (by decide),keep h.ref (by decide) (by decide),
    keep h.vtable (by decide) (by decide),keep h.tag (by decide) (by decide)⟩

theorem Chain.transport (h : Chain b m k id prev xs)
    (keep : ∀ {a}, a ∈ xs → Slot.Frame b a → Copy b m n a) :
    Chain b n k id prev xs := by
  induction xs generalizing prev with
  | nil => trivial
  | cons a ys ih =>
    have copy : Copy b m n a := keep List.mem_cons_self h.1.frame
    exact ⟨h.1.change (copy h.1.second (by decide)) (fun w ok _ => copy w ok),
      ih h.2 fun mem => keep (List.mem_cons_of_mem _ mem)⟩

theorem Bucket.transport (h : Bucket b m k id xs)
    (header : ∀ {off x}, Word m (field k off) 8 x → off ∈ [0,8,16,24] → Word n (field k off) 8 x)
    (keep : ∀ {a}, a ∈ xs → Slot.Frame b a → Copy b m n a) :
    Bucket b n k id xs :=
  ⟨header h.head (by decide),header h.tail (by decide),header h.length (by decide),
    header h.label (by decide),h.nodup,h.chain.transport keep⟩

theorem Stored.transport (h : Stored b m model)
    (counter : Word n ListId.counter 8 model.source)
    (sum : Word n totalPA 8 model.amount)
    (header : ∀ {k}, k < 32 → ∀ {off x}, Word m (field k off) 8 x → off ∈ [0,8,16,24] →
      Word n (field k off) 8 x)
    (keep : ∀ {a}, Slot.Frame b a → Copy b m n a) : Stored b n model :=
  ⟨h.issued,counter,sum,fun j cap => (h.bucket j cap).transport (header cap)
    fun _ f => keep f,fun f outside => keep f (h.outside f outside) (by decide)⟩

theorem Stored.initial (empty : Buddy.Empty m) (counter : Word m ListId.counter 8 1)
    (outside : ∀ {a}, Slot.Frame b a → Word m (Slot.pa b a 7) 8 0) :
    Stored b m Model.initial := by
  refine ⟨Model.initial_issued,counter,(empty.list (by decide : 0 < 32)).total,?_,fun f _ => outside f⟩
  intro j small
  have list := empty.list small
  exact ⟨list.head,list.tail,list.length,list.id,List.nodup_nil,True.intro⟩

theorem fieldBounds (small : k < 32) {off : PAddr} (ok : off ∈ [0,8,16,24]) :
    buddyListsPA.toNat ≤ (field k off).toNat ∧
    (field k off).toNat+8 ≤ buddyListsPA.toNat+buddyListBytes := by
  have all : ∀ i : Fin 32, ∀ j : Fin 4,
      let a := field i.val (BitVec.ofNat 64 (8*j.val))
      buddyListsPA.toNat ≤ a.toNat ∧ a.toNat+8 ≤ buddyListsPA.toNat+buddyListBytes := by decide +kernel
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl
  · exact all ⟨_,small⟩ 0
  · exact all ⟨_,small⟩ 1
  · exact all ⟨_,small⟩ 2
  exact all ⟨_,small⟩ 3

theorem Stored.keep {v size} (h : Stored b m model) (p : Plan b) (edit : Writes m n v size)
    (counter : apart v size ListId.counter 8 := by decide +kernel)
    (lists : apart v size buddyListsPA buddyListBytes := by decide +kernel)
    (low : v.toNat+size ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Stored b n model := by
  have total : buddyListsPA.toNat ≤ totalPA.toNat ∧
      totalPA.toNat + 8 ≤ buddyListsPA.toNat + buddyListBytes := by decide +kernel
  unfold apart at lists
  refine h.transport (edit.keep h.source counter)
    (edit.keep h.amount (by unfold apart; omega)) ?_ ?_
  · intro k cap off x w ok
    have bounds := fieldBounds cap ok
    exact edit.keep w (by unfold apart; omega)
  intro a frame j x w ok
  exact edit.keep w (.inl (Nat.le_trans low (frame.afterDataAt p j ok)))

end M0.Runtime.FrameAllocator.Lists
