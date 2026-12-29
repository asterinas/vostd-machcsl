import M0.Runtime.Metadata.Borrow.Leaf.Args

/-! The actual SW determines the argument bytes read by from_repr.
ISA byte 11 and the status byte are projected from full boot words. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Unwind (rootSP)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s : State} {a pa n word : PAddr} {bank : RamBank}

private theorem readyFor (h : Ready bank s a pa n word)
    (tag : Word (argMem s.mem a) (physical (rootSP+104)) 1 2)
    (cache : Word (argMem s.mem a) (physical (rootSP+104+1)) 1 4)
    (perms : Word (argMem s.mem a) (physical (rootSP+104+2)) 1 3)
    (extra : Word (argMem s.mem a) (physical (rootSP+104+3)) 1 2)
    (armed : Word (argMem s.mem a) (physical (KA.isaExtensions+16)) 1 2)
    (isa : Word (argMem s.mem a) (physical (KA.isaExtensions+11)) 1 (byte word)) :
    PageEntry.Ready (prepared s a) a (byte word) := by
  have sp : (prepared s a).regs.get 2 = rootSP := h.sp
  have ptr : (prepared s a).regs.get 10 = rootSP+104 := rfl
  obtain ⟨_,page,writes⟩ := h.pair
  refine ⟨?_,?_,?_,?_,?_,?_,?_,h.check,?_,?_,?_,?_,?_⟩
  all_goals simp only [Encode.saved,Encode.link,Encode.savedRA,Encode.localSP,Encode.slot,sp,ptr]
  · exact ⟨by decide +kernel,other tag (by decide +kernel) _⟩
  · exact ⟨by decide +kernel,other cache (by decide +kernel) _⟩
  · exact ⟨by decide +kernel,other perms (by decide +kernel) _⟩
  · exact ⟨by decide +kernel,other extra (by decide +kernel) _⟩
  · exact ⟨by decide +kernel,other page (by decide +kernel) _⟩
  · exact ⟨by decide +kernel,other armed (by decide +kernel) _⟩
  · exact ⟨by decide +kernel,other isa (by decide +kernel) _⟩
  · decide +kernel
  · decide +kernel
  · apply writes.has; apply h.space; decide +kernel
  · apply writes.has; apply h.space; decide +kernel
  decide +kernel

theorem prepare [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready bank s a pa n word) :
    Binary.path phys K cpu cfg entry (s.own cpu) (Early.code args) Update.fromReprPC
      iprop(∃ t : State, ⌜Prepared s t a word⌝ ∗ t.own cpu) := by
  have path := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (build h)
  apply Binary.path.consequence path .rfl
  obtain ⟨arg,_,writes⟩ := h.pair
  have status := writes.keep h.armed (by decide +kernel)
  have info := writes.keep h.isa (by decide +kernel)
  unfold State.own
  dsimp only [prepared]
  iintro ⟨Hr,Hm⟩
  ihave %tag := Segment.subword (p := physical (rootSP+104)) (i := 0)
    arg (by decide +kernel) (by decide) $$ Hm
  ihave %cache := Segment.subword (p := physical (rootSP+104+1)) (i := 1)
    arg (by decide +kernel) (by decide) $$ Hm
  ihave %perms := Segment.subword (p := physical (rootSP+104+2)) (i := 2)
    arg (by decide +kernel) (by decide) $$ Hm
  ihave %extra := Segment.subword (p := physical (rootSP+104+3)) (i := 3)
    arg (by decide +kernel) (by decide) $$ Hm
  ihave %armed := Segment.subword (p := physical (KA.isaExtensions+16)) (i := 0)
    status (by decide +kernel) (by decide) $$ Hm
  ihave %isa := Segment.subword (p := physical (KA.isaExtensions+11)) (i := 3)
    info (by decide +kernel) (by decide) $$ Hm
  iexists (State.mk (assemble s.regs a) (argMem s.mem a))
  iframe Hr Hm
  ipureintro
  exact ⟨rfl,readyFor h tag cache perms extra armed isa,writes⟩

end M0.Runtime.Metadata.Borrow.Leaf
