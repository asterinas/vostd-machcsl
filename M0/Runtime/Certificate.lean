import M0.Runtime.Console

/-! An ELF checked on one board can be reused on another. The target
only needs to cover the linked bootstrap window. Device tree placement
and firmware encodings are checked separately for each boot. -/

namespace M0.Runtime
open MachCSL

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

variable {source : Board} [platform : Board] [BootWindow] {img : Image}

private theorem bytes {a : PAddr} {n : Nat} {w : BitVec (8 * n)}
    (h : @Image.initialBytes source img a n w = true)
    (within : kernelWindow.contains a n) : img.initialBytes a n w = true := by
  simp only [Image.initialBytes, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  intro j hj
  exact ⟨(BootImage.ram_offset (BootWindow.ram within) j hj).1, (h j hj).2⟩

private theorem moveLayout (h : @Image.layoutOK source img = true) : img.layoutOK = true := by
  have hp : fetchPCs.all (fun a => decide (kernelWindow.contains a 4)) = true := by decide +kernel
  have hw : ownedWords.all (fun a => decide (kernelWindow.contains a 8)) = true := by decide +kernel
  simp only [Image.layoutOK, Bool.and_eq_true, List.all_eq_true] at h ⊢
  constructor
  · intro a ha
    exact ⟨bytes (h.1 a ha).1 (of_decide_eq_true (List.all_eq_true.mp hp a ha)), (h.1 a ha).2⟩
  intro a ha
  exact ⟨⟨bytes (h.2 a ha).1.1 (of_decide_eq_true (List.all_eq_true.mp hw a ha)),
    (h.2 a ha).1.2⟩, (h.2 a ha).2⟩

theorem moveCode {rows : Switch.Code}
    (h : @Image.codeLayout source img rows = true)
    (within : (Mapped.pcs rows).all (fun a => decide (kernelWindow.contains a 4)) = true) :
    img.codeLayout rows = true := by
  simp only [Image.codeLayout, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h within ⊢
  intro a ha
  exact ⟨BootWindow.ram (within a ha), (h a ha).2⟩

theorem moveSlots {slots : Slots} (hs : @Image.slotsLayout source img slots = true)
    (hw : slots.all (fun q => decide (kernelWindow.contains q.1 q.2)) = true) :
    img.slotsLayout slots = true := by
  simp only [Image.slotsLayout, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs hw ⊢
  intro q hq
  exact ⟨BootWindow.ram (hw q hq), (hs q hq).2⟩

theorem Assembly.onBoard (h : @Assembly source img) : Assembly img := by
  obtain ⟨entry, bare, switch, identity, high, bss, hl, hb, linear⟩ := h
  refine ⟨entry, bare, switch, identity, high, bss, moveLayout hl, ?_, linear⟩
  simp only [Image.bssLayoutOK, Bool.and_eq_true] at hb ⊢
  obtain ⟨⟨⟨⟨ha, hc⟩, hd⟩, he⟩, hf⟩ := hb
  exact ⟨⟨⟨⟨ha, moveCode hc (by decide +kernel)⟩, hd⟩, he⟩, hf⟩

theorem Console.onBoard (h : @Console source img) : Console img := by
  obtain ⟨ha, rust, hr⟩ := h
  refine ⟨Assembly.onBoard ha, rust, ?_⟩
  simp only [Image.rustLayoutOK, Bool.and_eq_true] at hr ⊢
  obtain ⟨⟨hc, hs⟩, hp⟩ := hr
  refine ⟨⟨moveCode hc (by decide +kernel), ?_⟩, hp⟩
  exact moveSlots hs (by decide +kernel)

end M0.Runtime
