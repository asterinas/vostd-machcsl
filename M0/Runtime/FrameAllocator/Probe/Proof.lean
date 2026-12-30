import M0.Runtime.FrameAllocator.Probe.Locate

/-! The maximal order bypasses the probe. Otherwise a descriptor
outside the tracked range is a normal miss. A tracked address yields
a checked pointer and supplies the tag for the dynamic LD. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1250000

variable {s t : State} {lo id : PAddr} {k : Nat} {b : BootConfig}

theorem fieldAfter (small : k < 32) : ListId.counter.toNat + 8 ≤ (field k).toNat :=
  (by decide +kernel : ∀ i : Fin 32, ListId.counter.toNat + 8 ≤ (field i.val).toNat) ⟨k,small⟩

theorem inputs (h : Search b s lo k id) {owner : PAddr} (w : Word s.mem (field k) 8 owner) :
    Insertion.Lookup.Inputs b s lo Buddy.set Insert.sp k globalRank.top id owner :=
  ⟨rankInputs h.toInputs,h.sp,h.cursor,h.size,h.aligned,h.pub,h.space,Insert.stack,
    fun _ => h.tag,⟨Buddy.legalVA h.small 24,w⟩,
    Nat.le_trans (by decide +kernel) (fieldAfter h.small)⟩

theorem reached (b : BootConfig) (lo : PAddr) (k : Nat) :
    Insertion.Lookup.reached globalRank b lo k = assigned b lo k := by
  simp only [Insertion.Lookup.reached,assigned,Insertion.Inspect.active,globalRank,Bool.and_assoc]

theorem routeEq (b : BootConfig) (lo : PAddr) (k : Nat) :
    Insertion.Lookup.trace Insert.entry globalRank globalCode b lo k = trace b lo k := by
  unfold Insertion.Lookup.trace trace
  rw [reached]
  have eq : Insertion.Lookup.approach globalRank globalCode b lo k = approach b lo k := by
    simp only [Insertion.Lookup.approach,approach,maximal,lookup,untilLookup,selectSites,
      Insertion.Rank.sites,Insertion.Inspect.approach,globalRank,globalCode,List.append_assoc]
  rw [eq]
  rfl

end M0.Runtime.FrameAllocator.Probe
