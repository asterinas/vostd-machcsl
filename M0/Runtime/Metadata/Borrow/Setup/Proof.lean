import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Setup.Args

/-! The final instructions compute the allocator references, complete the
stack locals, and jump over the loop body to the address computation. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core)
open Capture (setupPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

def refOps : List Instruction :=
  let p := setupPC
  [⟨p+48,p+52,.core (.simple (.addi 27 10 0xff8))⟩,
   ⟨p+52,p+56,.core (.simple (.auipc 10 (PcRel.hi20 (p+52) allocator)))⟩,
   ⟨p+56,p+60,.core (.simple (.auipc 9 (PcRel.hi20 (p+56) KA.maxPaddr)))⟩,
   ⟨p+60,p+64,.core (.simple (.addi 21 10 (PcRel.lo12 (p+52) allocator)))⟩,
   ⟨p+64,p+68,.core (.simple (.auipc 10 (PcRel.hi20 (p+64) allocRef)))⟩,
   ⟨p+68,p+72,.core (.simple (.addi 10 10 (PcRel.lo12 (p+64) allocRef)))⟩,
   ⟨p+72,p+74,.store .sd 2 10 40⟩,
   ⟨p+74,p+78,.core (.simple (.lui 10 0x2030))⟩,
   ⟨p+78,p+82,.core (.simple (.auipc 11 (PcRel.hi20 (p+78) KA.maxPaddr)))⟩,
   ⟨p+82,p+84,.store .sd 2 11 32⟩,
   ⟨p+84,p+88,.core (.simple (.addi 10 10 0x402))⟩,
   ⟨p+88,p+90,.store .sd 2 10 16⟩,
   ⟨p+90,p+92,.store .sd 2 27 80⟩,
   ⟨p+92,p+94,.jump 0 0xcc⟩]

theorem decoded : sites.map Site.instruction = initOps ++ (argOps ++ refOps) := by kernel_rfl

variable {s : State} {base start : PAddr}

private theorem finalRegs (r : RegMap) (a b : PAddr) :
    let t := ((loaded r a b).set 27 indexMask).set 10 (PcRel.upper (rv_next% setupPC [21]) allocator)
    let u := ((t.set 9 info).set 21 allocator).set 10 (PcRel.upper (rv_next% setupPC [24]) allocRef)
    (((u.set 10 allocRef).set 10 0x2030000).set 11 limitRef).set 10 leafFlags = result r := by
  simp only [loaded,initialized,result,RegMap.set_set_same,
    RegMap.set_comm _ 23 22 _ _ (by decide),
    RegMap.set_comm _ 10 25 _ _ (by decide),
    RegMap.set_comm _ 10 11 _ _ (by decide),
    RegMap.set_comm _ 10 9 _ _ (by decide),
    RegMap.set_comm _ 10 27 _ _ (by decide),
    RegMap.set_comm _ 10 21 _ _ (by decide),
    RegMap.set_comm _ 11 9 _ _ (by decide),
    RegMap.set_comm _ 11 27 _ _ (by decide),
    RegMap.set_comm _ 11 21 _ _ (by decide),
    RegMap.set_comm _ 9 27 _ _ (by decide)]

private theorem finish {m : Memory} {r : RegMap}
    (slots : CanStore m ((remaining r base start).drop 3)) :
    execute imageBank (rv_next% setupPC [20]) ⟨loaded r base start,m⟩ refOps =
      some (loopPC,⟨result r,install m ((remaining r base start).drop 3)⟩) := by
  simp only [remaining,List.drop_succ_cons,List.drop_zero] at slots
  unfold refOps
  erw [core 27 indexMask,core 10 (PcRel.upper (rv_next% setupPC [21]) allocator),core 9 info,core 21 allocator,
    core 10 (PcRel.upper (rv_next% setupPC [24]) allocRef),core 10 allocRef,Segment.save slots,
    core 10 0x2030000,core 11 limitRef,Segment.save slots.tail,
    core 10 leafFlags,Segment.save slots.tail.tail,Segment.save slots.tail.tail.tail]
  rw [← finalRegs r base start]
  rfl

private theorem executeAll (h : Ready s base start) :
    execute imageBank setupPC s (initOps ++ (argOps ++ refOps)) =
      some (loopPC,⟨result s.regs,install s.mem (writes s.regs base start)⟩) := by
  obtain ⟨firstReady,more⟩ := CanStore.split (us := first s.regs) h.slots
  have last := (CanStore.split (us := (remaining s.regs base start).take 3)
    (vs := (remaining s.regs base start).drop 3) more).2
  erw [init firstReady,args h,finish last]
  unfold writes
  rw [install_append]
  rfl

theorem run (h : Ready s base start) :
    ∃ t, Early.run setupPC s sites imageBank = some (loopPC,t) ∧ Post s t base start := by
  have sep := (List.pairwise_cons.mp (List.pairwise_cons.mp h.distinct).2).2
  refine ⟨_,Instruction.link decoded (executeAll h),rfl,rfl,?_,installed ..,?_⟩
  · intro item hi
    exact ⟨(h.slots _ (List.mem_map_of_mem hi)).1,saved h.slots sep item hi⟩
  intro a k x old away
  exact preserve _ old (fun i hi => away _ (List.mem_map_of_mem (f := Prod.fst) hi))

end M0.Runtime.Metadata.Borrow.Setup
