import M0.Runtime.Metadata.Retain
import M0.Runtime.Allocation.Call

/-! From the AP setup call in ostd::init to the first formatting call.
The number of harts changes both the loop count and the initial table
size. The one-hart path skips both allocations. -/
namespace M0.Runtime.Metadata
open MachCSL LeanRV64D M0.Early M0.Regions.Normalize Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def suffixBlocks (b : BootConfig) := Allocation.blocks b + 1 + 57

/-- All copied doublewords at the formatting call, tied to the page
seen by each memcpy. They may include that iteration's allocator cursor. -/
def Pages (b : BootConfig) (input output : Memory) : Prop :=
  ∃ start, Allocation.Writes input start Allocation.framePA 80 ∧
    ∀ i < b.harts-1, Allocation.Snapshot b start output i

structure Arguments (b : BootConfig) (s : State) : Prop where
  stack : s.regs.get 2 = KernelInit.linked.second
  gp : bootGP s.regs
  harts : BitVec.extractLsb' 0 32 (s.regs.get 8) = Allocation.harts b
  contents : Allocation.Contents b s.mem
  fixed : Allocation.Fixed b s.mem
  regions : Report.Regions b s.mem

variable {b : BootConfig} {m : Memory} {s t : State}

theorem copied (p : Allocation.Plan b) (h : Allocation.AtMeta b m s)
    (pres : Retains s.mem t.mem) : Pages b m t.mem := by
  obtain ⟨start,w,snapshots⟩ := h.pages
  refine ⟨start,w,?_⟩
  intro i hi
  obtain ⟨src,changes,fields,words⟩ := snapshots i hi
  refine ⟨src,changes,fields,?_⟩
  intro j hj
  obtain ⟨x,source,result⟩ := words j hj
  refine ⟨x,source,pres result ?_⟩
  apply copySafe p ⟨i,hi⟩ (off := BitVec.ofNat 64 (8*j))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

/-- The AP allocator and metadata path preserve every input word
outside their combined write footprint. -/
theorem completeRetaining (p : Allocation.Plan b) (bound : metaStart b ≤ Allocation.linearLimit)
    (space : Allocation.Space b s.mem) (args : Arguments b s) :
    ∃ t, program.run b.ram Allocation.invoke s (suffixBlocks b) = some (KA.fmtWrite,t) ∧
      Report b t ∧ Pages b s.mem t.mem ∧
      ∀ {a n v}, Word s.mem a n v → Allocation.Stable a n → untouched a n →
        Word t.mem a n v := by
  have before := space.before p bound args.contents
  obtain ⟨u,exec,out⟩ := Allocation.fromCaller p bound args.stack args.gp args.harts before
  have src := out.source space args.fixed args.regions
  obtain ⟨v,log,post,preserve⟩ := finish p.layout out.link out.stack out.gp src
  refine ⟨v,Replay.Program.chain exec log,post.report p preserve out.id out.count
    (out.fixed args.fixed) out.allocator out.copies,copied p out preserve,?_⟩
  intro a n v word stable safe
  exact preserve (out.keep word stable) safe

theorem complete (p : Allocation.Plan b) (bound : metaStart b ≤ Allocation.linearLimit)
    (space : Allocation.Space b s.mem) (args : Arguments b s) :
    ∃ t, program.run b.ram Allocation.invoke s (suffixBlocks b) = some (KA.fmtWrite,t) ∧
      Report b t ∧ Pages b s.mem t.mem ∧
      ∀ id, Word s.mem Rust.hartPA 4 id → Word t.mem Rust.hartPA 4 id := by
  obtain ⟨t,run,report,pages,keep⟩ := completeRetaining p bound space args
  exact ⟨t,run,report,pages,fun _ word => keep word (by decide +kernel) (by decide +kernel)⟩

end M0.Runtime.Metadata
