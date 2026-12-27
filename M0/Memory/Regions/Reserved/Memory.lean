import M0.Memory.Regions.Reserved.Path

/-! Share the two-byte overlaps with previously visited compressed
instructions on both sides of new control-flow edges. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def reservedPCs := dramPCs ++ Reserved.extraRows.map Prod.fst

theorem reserved_count : reservedPCs.length = 2317 ∧ reservedPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

def overlapBytes (pairs : List (PAddr × PAddr)) :=
  pairs.flatMap fun p => BootImage.window p.2 2

theorem overlap_known (old : Switch.Code) (pairs : List (PAddr × PAddr))
    (h : pairs.all (fun p => (Mapped.pcs old).contains p.1 && decide (inRam p.1 4) &&
      decide (inRam p.2 2) && p.1.toNat ≤ p.2.toNat && p.2.toNat + 2 ≤ p.1.toNat + 4) = true) :
    SharedCode old (overlapBytes pairs) := by
  intro a ha
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp ha
  have hv := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hv
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hv
  have := (BootImage.mem_window h3).mp hm
  exact ⟨p.1, h1, h2, (BootImage.mem_window h2).mpr ⟨by omega, by omega⟩⟩

namespace Reset

def reservedPairs : List (PAddr × PAddr) :=
  [(phys KA.findNode + 0x58, phys KA.findNode + 0x5a),
   (phys KA.nodeFind + 0x116, phys KA.nodeFind + 0x116),
   (phys KA.nodeFind + 0x3d4, phys KA.nodeFind + 0x3d6),
   (phys KA.memchrAligned + 0x12, phys KA.memchrAligned + 0x12)]

def reservedIntervals : Slots :=
  [(phys KA.parse_memory_regions + 0x220, 0x1c), (phys KA.findNode + 0x5c, 0x22),
   (phys KA.nodeFind + 0x112, 4), (phys KA.nodeFind + 0x3d8, 6),
   (phys KA.nodeFind + 0x414, 0xe), (phys KA.memchrAligned + 0xa, 8)]

theorem reserved_shared : SharedCode dramRows (overlapBytes reservedPairs) :=
  overlap_known _ _ (by decide +kernel)

theorem reserved_free : ∀ a ∈ unread Reserved.extraRows (overlapBytes reservedPairs),
    afterDram.free a.toNat :=
  afterDram.freshBytes reservedIntervals _ _ (by decide +kernel) (by decide +kernel)

structure ReservedInput (img : Image) (data : Fdt.Header) : Prop extends DramInput img data where
  lookup : Reserved.inputOK (roBytes img) (fun i => data (40 + i)) = true
  lookupCode : codeOK img Reserved.extraRows = true
  lookupLayout : img.codeLayout Reserved.extraRows = true

theorem ReservedInput.extension {img : Image} {data : Fdt.Header} (h : ReservedInput img data) :
    Extension img afterDram dramRows Reserved.extraRows :=
  ⟨h.toDramInput.extension.checked, h.lookupCode, h.lookupLayout,
    ⟨_, reserved_shared, reserved_free⟩⟩

def afterReserved := afterDram.takeRows Reserved.extraRows

end Reset
end M0
