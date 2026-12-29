import M0.Code.Advance
import M0.Runtime.Allocation.Fill

/-! After memset, the compiler rounds the linked template length to
one page, records the source symbol and sets the first table pointer.
The resulting state satisfies the outer loop invariant at index zero. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Seed

def prepare (x : PAddr) (r : RegMap) :=
  let s := (r.set 10 (PcRel.upper fillLink KA.cpuLocal)).set 11 (PcRel.upper (rv_next% fillLink [1]) KA.cpuLocalEnd)
  let t := ((s.set 10 KA.cpuLocal).set 11 KA.cpuLocalEnd).set 11 (KA.cpuLocalEnd - KA.cpuLocal)
  let u := ((t.set 10 4095).set 10 (4095 + (KA.cpuLocalEnd - KA.cpuLocal))).set 11 mask
  let v := ((u.set 12 0xffffffffffffe000).set 18 4096).set 12 0x7ffffffffffff000
  ((v.set 19 (PcRel.upper (rv_pc% KA.copyBsp [56]) KA.cpuLocal)).set 19 KA.cpuLocal).set 23 (direct x)

variable {b : BootConfig} {r : RegMap}

theorem enter {allowHigh : Bool} (p : Plan b allowHigh) (h : FillLive b r) (m : Memory) :
    program.run b.ram fillLink ⟨r,m⟩ 3 = some (loopPC, ⟨prepare (table b) r,m⟩) ∧
    LoopRegs b 0 (prepare (table b) r) ∧ (prepare (table b) r).get 3 = r.get 3 := by
  have run :
      program.run b.ram fillLink ⟨(r.set 19 4096).set 9 (direct (table b)),m⟩ 3 =
        some (loopPC, ⟨prepare (table b) ((r.set 19 4096).set 9 (direct (table b))),m⟩) := by
    rw [p.table_eq]
    rfl
  rw [set_known _ _ _ h.page, set_known _ _ _ h.tablePtr] at run
  exact ⟨run, ⟨h.sp,h.count,h.tablePtr,rfl,rfl,h.todo,h.linear,(ptr_zero b).symm⟩,rfl⟩

end Seed

def seedBlocks (b : BootConfig) := 13 + 2 + (4 + wordCount b + 3) + 3

variable {b : BootConfig} {m : Memory} {r : RegMap}

/-- The memset caller uses only these registers from the allocator.
Hide the remaining scratch registers, including the two pool bounds. -/
theorem seedAt {arena : Pools.Arena} {upper : PAddr} {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts)
    (limit : copiesStart b ≤ linearLimit) (bank : arena.ram = b.ram)
    (req : Request arena (table b) (tableSize b)) (args : TableArgs b r)
    (fields : Fields arena m (table b) 0 upper) (src : Template m) (padding : TableSpace b m) :
    ∃ t : State, program.run b.ram KA.earlyAlloc ⟨r,m⟩ (seedBlocks b) = some (loopPC,t) ∧
      LoopRegs b 0 t.regs ∧ t.regs.get 3 = r.get 3 ∧ Changes m t.mem ∧
      Fields arena t.mem (dst b 0) 0 upper ∧ Template t.mem ∧
      ∀ i < wordCount b, Report.Word t.mem (slot b i) 8 0 := by
  obtain ⟨alloc,live,gp,ok,addr,len,f⟩ := allocateTable p multi bank req args fields
  let out := returned m tableLink (dst b 0)
  have call := fillCall b out ok addr len
  have frame := Shape.returned m tableLink (dst b 0)
  have cells : TableSpace b out := fun i hi => frame.has (padding i hi)
  obtain ⟨⟨s,u⟩, run, regs, gp', cleared⟩ := fill p multi limit live.args cells
  obtain ⟨enter, step, last⟩ := Seed.enter p regs u
  have trace := transfer (transfer (transfer alloc call) run) enter
  have f' := cleared.fields p (Nat.le_refl _) f
  have src' := (src.returned tableLink (dst b 0)).keep p cleared.toWrites (Nat.le_refl _)
  exact ⟨⟨Seed.prepare (table b) s,u⟩,trace,step,last.trans (gp'.trans gp),
    (Changes.returned _ _ _).trans (.arena p (Nat.le_refl _) cleared.toWrites),f',src',cleared.zero⟩

theorem seed {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (limit : metaStart b ≤ linearLimit)
    (args : TableArgs b r) (fields : Fields b m (table b)) (src : Template m)
    (backing : Backing b m) (padding : TableSpace b m) :
    ∃ t : State, program.run b.ram KA.earlyAlloc ⟨r,m⟩ (seedBlocks b) = some (loopPC,t) ∧
      Loop b 0 t ∧ t.regs.get 3 = r.get 3 ∧ Changes m t.mem ∧
      ∀ i < wordCount b, Report.Word t.mem (slot b i) 8 0 := by
  obtain ⟨t,run,regs,gp,change,f,template,zero⟩ :=
    seedAt p multi (Nat.le_trans p.startLimit limit) rfl (Request.tableRequest p multi) args fields src padding
  exact ⟨t,run,⟨regs,Nat.zero_le _,backing.keep change.toShape,f,template,
    fun _ h => False.elim (by omega)⟩,gp,change,zero⟩

theorem throughCopies (p : Plan b) (multi : 1 < b.harts) (limit : metaStart b ≤ linearLimit)
    (args : TableArgs b r) (fields : Fields b m (table b)) (src : Template m)
    (backing : Backing b m) (padding : TableSpace b m) :
    ∃ t : State, program.run b.ram KA.earlyAlloc ⟨r,m⟩
        (seedBlocks b + (b.harts-1)*538) = some (exitPC,t) ∧
      LoopRegs b (b.harts-1) t.regs ∧ t.regs.get 3 = r.get 3 ∧
      Report.Allocator b t.mem ∧ (∀ i : Fin (b.harts - 1), Report.Copy b t.mem i) ∧
      History b m t.mem (b.harts-1) := by
  obtain ⟨s, run, inv, gp, delta, _⟩ := seed p multi limit args fields src backing padding
  obtain ⟨t, tail, out, gp', hist⟩ := inv.run p limit (Nat.le_refl _) delta
  rw [show loopNext b 0 = loopPC from ite_eq_left (show 0 < b.harts - 1 by omega),
    show loopNext b (b.harts-1) = exitPC from ite_eq_right (Nat.lt_irrefl _)] at tail
  exact ⟨t, transfer run tail, out.regs, gp'.trans gp, out.mem.report.1, out.mem.report.2, hist⟩

end M0.Runtime.Allocation
