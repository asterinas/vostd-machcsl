import M0.Runtime.Kspace.Cache.Batch.Proof

/-! Instantiate the layout at the live one-page cache on the boot
processor. Payloads come from the allocator, never from the ELF. -/
namespace M0.Runtime.Kspace.Cache.Batch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read core load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {base a : PAddr} {hit : Bool}
open Iris

theorem primary : Layout KA.frameCache := by
  constructor
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : ((released KA.frameCache 0 true).map Prod.fst).all
        (fun addr => decide (legal addr 8 imageBank = true)) = true) v hv)
  · exact fun v hv => of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : ((released KA.frameCache 0 true).map Prod.fst).all
        (fun addr => decide ((physical KA.frameCache).toNat ≤ (physical addr).toNat ∧
          (physical addr).toNat+8 ≤ (physical KA.frameCache).toNat+112)) = true) v hv)
  · decide +kernel

theorem ready (ptr : s.regs.get 18 = KA.frameCache) (page : s.regs.get 19 = 4096)
    (tag : s.regs.get 10 = if hit then 1 else 0)
    (borrow : Word s.mem Enter.borrowPA 8 (-1)) (count : Word s.mem Enter.countPA 8 0)
    (room : hit = true → ∀ i, Has s.mem (physical (pageVA KA.frameCache i)) 8) :
    Ready s KA.frameCache (s.regs.get 11) hit :=
  ⟨ptr,page,tag,rfl,borrow,count,room,primary⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready s base a hit) :
    (contract (GF := GF) cpu s base a hit).Valid phys K cpu cfg :=
  Route.valid (post := fun t => Post s t base a hit) cpu hc bank access (run h)

end M0.Runtime.Kspace.Cache.Batch
