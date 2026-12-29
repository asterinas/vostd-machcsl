import M0.Runtime.Allocation.Checks
import M0.Runtime.Metadata.Cells
import M0.Runtime.Coverage

/-! Execute EarlyFrameAllocator using the linked dispatch table.
The fixtures supply the live caller slot, lock and allocator fields.
All paths must restore the caller, release the lock, and update only
the cursor belonging to the selected pool. -/

namespace Tests.M0.Spill
open MachCSL _root_.M0 M0.Runtime M0.Early M0.Runtime.Allocation
open M0.Regions.Normalize

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private def initial (low high amount highLimit : PAddr) : State :=
  let r : RegMap := fun _ => 0
  let m := [Metadata.slot savedPC 8 0, Metadata.slot Report.alloc 4 0,
            Metadata.slot (Report.alloc+8) 8 1, Metadata.slot (Report.alloc+0x10) 8 0x80290000,
            Metadata.slot (Report.alloc+0x18) 8 0x100000000, Metadata.slot (Report.alloc+0x20) 8 0x100000000,
            Metadata.slot (Report.alloc+0x28) 8 highLimit, Metadata.slot bump 8 low,
            Metadata.slot (Report.alloc+0x38) 8 high]
  ⟨args ((r.set 1 KA.frameMeta).set 2 callerSP) amount,m⟩

private def check (ram : RamBank) (limit : PAddr) (steps : Nat) (lo hi n : PAddr)
    (expect : Option PAddr) (lo' hi' : PAddr) : Bool := Id.run do
  let some (ret,t) := program.run ram KA.earlyAlloc (initial lo hi n limit) steps | return false
  let some (l,_) := access bump 8 none t.mem | return false
  let some (h,_) := access (Report.alloc+0x38) 8 none t.mem | return false
  let some (lock,_) := access Report.alloc 4 none t.mem | return false
  return ret == KA.frameMeta && t.regs.get 1 == KA.frameMeta && t.regs.get 2 == callerSP &&
    lock == 0 && l == lo' && h == hi' &&
    match expect with
    | some a => t.regs.get 10 == 1 && t.regs.get 11 == a
    | none => t.regs.get 10 == 0

private def test := check ⟨0x80000000,0x100000000⟩ 0x17fe00000

-- Exact fit below 4 GiB, spill from the same position, and a second
-- allocation after the high cursor has already moved.
example : test 13 0xfffff000 0x100000000 4096 (some 0xfffff000)
    0x100000000 0x100000000 = true := by kernel_rfl
example : test 16 0xfffff000 0x100000000 8192 (some 0x100000000)
    0xfffff000 0x100002000 = true := by kernel_rfl
example : test 16 0x100000000 0x100002000 4096 (some 0x100002000)
    0x100000000 0x100003000 = true := by kernel_rfl

-- The same request fits exactly or exceeds the high pool by one page.
example : test 16 0xfffff000 0x17fdfe000 8192 (some 0x17fdfe000)
    0xfffff000 0x17fe00000 = true := by kernel_rfl
example : test 15 0xfffff000 0x17fdff000 8192 none
    0xfffff000 0x17fdff000 = true := by kernel_rfl

private def big := { bootConfig with harts := 2, ram := ⟨0x80000000,128 * 2^30⟩, dtbReserve := 0x200000 }

example : big.Valid := by constructor <;> decide +kernel
example : ¬lowRoom big ∧ highRoom big ∧ room big ∧ metaStart big = 0x80292000 ∧
    FrameMeta.bytesFor big.ram = 0x80000000 ∧ Pools.lowEnd (layoutFor big) = 0x100000000 ∧
    Pools.highStart (layoutFor big) = 0x100000000 ∧
    Pools.highEnd (layoutFor big) = 0x207fe00000 := by decide +kernel

example : check big.ram (Pools.highEnd (layoutFor big)) 16 (BitVec.ofNat 64 (metaStart big))
    (Pools.highStart (layoutFor big)) (BitVec.ofNat 64 (FrameMeta.bytesFor big.ram))
    (some 0x100000000) 0x80292000 0x180000000 = true := by kernel_rfl

-- This synthetic bank tests arithmetic at the RV64 boundary. Rounding
-- the aligned high cursor succeeds, then adding two pages wraps to zero.
private def extreme : RamBank := ⟨0x80000000,2^64 - 4096 - 0x80000000⟩
private def lastPage : PAddr := 0xffffffffffffe000

example : extreme.limit = 0xfffffffffffff000 ∧ lastPage.toNat % 4096 = 0 ∧
    lastPage.toNat + 4095 < 2^64 ∧ lastPage.toNat + 8192 = 2^64 ∧
    0xfffff000 + 8192 < 2^64 := by decide +kernel

example : check extreme 0xfffffffffffff000 16 0x100000000 lastPage 4096
    (some lastPage) 0x100000000 0xfffffffffffff000 = true := by kernel_rfl
example : check extreme 0xfffffffffffff000 14 0xfffff000 lastPage 8192
    none 0xfffff000 lastPage = true := by kernel_rfl

-- The failure entry starts inside the success piece. Taking both paths
-- adds only the successful store and its return tag to the common tail.
private def exits := Replay.Program.fork (rv_pc% KA.earlyAlloc [50])
    (.leaf Blocks.earlyAlloc_at48) (.leaf Blocks.earlyAlloc_at50)
private def success := Coverage.Seen.empty.mark (rv_pc% KA.earlyAlloc [48])
private def failure := Coverage.Seen.empty.mark (rv_pc% KA.earlyAlloc [50])

example : Coverage.count exits success = 7 ∧ Coverage.count exits failure = 5 ∧
    Coverage.count exits (success.mark (rv_pc% KA.earlyAlloc [50])) = 7 ∧
    Coverage.count exits (failure.mark (rv_pc% KA.earlyAlloc [48])) = 7 := by decide +kernel

example : Coverage.pcs exits failure = Blocks.earlyAlloc_at50.rows.map Prod.fst ∧
    Coverage.pcs exits (failure.mark (rv_pc% KA.earlyAlloc [48])) = Blocks.earlyAlloc_at48.rows.map Prod.fst :=
  by decide +kernel

end Tests.M0.Spill
