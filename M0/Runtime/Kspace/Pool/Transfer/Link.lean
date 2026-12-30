import M0.Runtime.Kspace.Pool.Transfer.Layout
import M0.Runtime.Kspace.Pool.Transfer.Proof

/-! Bind the recursive prefix to the caller's available stack and
the live address translation. The proof covers every representable
order with enough high-order failures and space for the prefix. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

variable {s : State} {src dst sp : PAddr} {k n d : Nat}

theorem descendAt (args : Args s src dst sp k) (space : Walk.StackSpace s.mem)
    (stack : sp = Stack.addr d) (al : d % 8 = 0) (hi : d ≤ initStackSize)
    (room : 64*n + 192 ≤ d) (high : n + 31 ≤ k) (fits : k < 2^64) :
    ∃ t, Route descentSites entry s entry t ∧ Descended s t src dst sp k n :=
  descend args space (layouts stack al hi room) high fits

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)

include hc bank access

theorem run (args : Args s src dst sp k) (space : Walk.StackSpace s.mem)
    (l : ∀ j < n, Layout (down sp j)) (high : n + 31 ≤ k) (fits : k < 2^64) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) descentRows entry (t.own cpu) ∧
      Descended s t src dst sp k n := by
  obtain ⟨t,route,post⟩ := descend args space l high fits
  exact ⟨t,route.path cpu hc bank access,post⟩

theorem valid (args : Args s src dst sp k) (space : Walk.StackSpace s.mem)
    (l : ∀ j < n, Layout (down sp j)) (high : n + 31 ≤ k) (fits : k < 2^64) :
    (contract cpu s src dst sp k n).Valid phys K cpu cfg :=
  Route.valid cpu hc bank access (descend args space l high fits)

end M0.Runtime.Kspace.Pool.Transfer
