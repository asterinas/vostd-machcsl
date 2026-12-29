import M0.Memory.FrameMeta
import M0.Runtime.Format.Coverage
import M0.Runtime.Format.Kspace
import M0.Runtime.Metadata.Cells
import M0.Runtime.Geometry.PoolBoot

/-! The same linked caller and loop serve low and high descriptor arrays.
Use a nonzero fill to detect stores into the reserved gap or final padding. -/

namespace Tests.M0.Descriptors
open MachCSL _root_.M0 M0.Runtime M0.Early M0.Regions.Normalize
open M0.Runtime.Metadata.Descriptor

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private def config (gib pa : Nat) : BootConfig :=
  let ram : RamBank := ⟨0x80000000,gib * 2^30⟩
  ⟨ram,2,0x200000,ram.limit-pa,4806⟩

private def small := config 8 0x27fe00000
private def big := config 128 0x207fe00000
private def giant := config 512 0x100000000

private def resume (b : BootConfig) : State :=
  let r : RegMap := fun _ => 0
  let a := Report.alloc
  let l := layoutFor b
  ⟨(r.set 2 FrameMeta.metaSP).set 18 b.limit,
   [Metadata.slot (Report.metaPA + 16) 8 (FrameMeta.trackedStart b),
    Metadata.slot (Report.metaPA - 8) 8 0x1234, Metadata.slot a 4 0,
    Metadata.slot (a+8) 8 1, Metadata.slot (a+16) 8 l.main.start,
    Metadata.slot (a+24) 8 (Pools.lowEnd l), Metadata.slot (a+32) 8 (Pools.highStart l),
    Metadata.slot (a+40) 8 (Pools.highEnd l), Metadata.slot (a+48) 8 (descriptorCursor b).tail,
    Metadata.slot (a+56) 8 (highCursor b).tail]⟩

private def check (b : BootConfig) (steps : Nat) (dest low high : PAddr) : Bool := Id.run do
  let some (pc,t) := program.run b.ram FrameMeta.resumePC (resume b) steps | return false
  let some (lo,_) := access Allocation.bump 8 none t.mem | return false
  let some (hi,_) := access (Report.alloc+56) 8 none t.mem | return false
  let some (ra,_) := access (Report.metaPA-8) 8 none t.mem | return false
  return pc == loopPC && t.regs.get 2 == FrameMeta.metaSP && ra == returnPC &&
    t.regs.get 11 == dest && t.regs.get 12 == headPtr dest && t.regs.get 13 == stopPtr dest b &&
    t.regs.get 19 == frames b && t.regs.get 9 == pages b && lo == low && hi == high

example : lowRoom small ∧ ¬lowRoom big ∧ ¬lowRoom giant ∧
    room big ∧ room giant ∧ covered small ∧ covered big ∧ covered giant := by decide +kernel

example : check small 19 0x80292000 0x88292000 0x100000000 = true := by kernel_rfl
example : check big 22 0x100000000 0x80292000 0x180000000 = true := by kernel_rfl
example : check giant 22 0x100002000 0x80292000 0x300002000 = true := by kernel_rfl

-- Check overlap across the reference prefix, both endpoints of the log,
-- the low descriptor allocation and the repeated initialization block.
private def caller (pc : PAddr) (s : State) : Nat → Option (List PAddr)
  | 0 => if pc == loopPC then some [] else none
  | n+1 => do
    let p ← M0.Runtime.program.lookup pc
    let (dest,t) ← p.run bootConfig.ram s
    return p.rows.map Prod.fst ++ (← caller dest t n)

private def referencePCs : Option (List PAddr × Nat) := do
  let setup ← caller FrameMeta.resumePC (resume bootConfig) 19
  let log := Format.Console.logTrace 8 8
  let body := Blocks.frameMeta_at129.rows.map Prod.fst
  let borrow := Format.Console.borrowCode.map Prod.fst
  let pcs := formatPCs ++ log.eraseDups ++ setup ++ body ++ borrow
  -- The unique windows include one complete skip, one prologue, both
  -- branches of the pointer test and one call. Count repeated visits to
  -- those windows, including both unwinds. Each unwind executes the
  -- same SD, jump, two cursor checks and epilogue. Count the SD and
  -- jump already included in the unique windows only once.
  let skips := Metadata.Borrow.Skip.count + 1 + Metadata.Borrow.Skip.secondCount +
    Metadata.Borrow.Walk.childCount + 512
  let repeated := skips * Metadata.Borrow.Skip.rows.length +
    2 * ((Metadata.Borrow.Skip.rows.take 3).length + Metadata.Borrow.Walk.rows.length) +
    Metadata.Borrow.Dive.rows.length
  let unwind := 2 * (1 + Metadata.Borrow.Unwind.edgeSites.length + Metadata.Borrow.Finish.rows.length) +
    Metadata.Borrow.Skip.rows.length + Metadata.Borrow.Update.rows.length +
    Metadata.Borrow.Encode.rows.length - Metadata.Borrow.Writeback.rows.length
  return (pcs, log.length + setup.length + body.length * FrameMeta.frameCount bootConfig.ram +
    borrow.length + repeated + unwind)

example : (referencePCs.map fun (pcs,steps) =>
    (pcs.length, Early.fresh 0 pcs, steps)) = some (formatPCs.length + 625,true,304106) := by
  rw [format_count.2.1]
  kernel_rfl

-- At two complete descriptors the back edge is taken exactly once.
private def sample (base : PAddr) : Bool := Id.run do
  let r : RegMap := fun _ => 0
  let regs := ((r.set 10 (-1)).set 12 (headPtr base)).set 13 (headPtr base + 128)
  let m : Memory := [⟨base,4096,fun _ => 0x5a⟩]
  let some (pc,t) := program.run giant.ram loopPC ⟨regs,m⟩ 2 | return false
  let some s := t.mem.head? | return false
  let expected : List PAddr := [0,0,0,0,0,-1,0x5a5a5a5a5a5a5a5a,0]
  return pc == exitPC && t.regs.get 12 == headPtr base + 128 &&
    (List.range 16).map (fun j => s.read (base + BitVec.ofNat 64 (8*j)) 8) ==
      expected ++ expected && s.read (base+128) 8 == 0x5a5a5a5a5a5a5a5a

example : sample 0x80292000 = true := by kernel_rfl
example : sample 0x100002000 = true := by kernel_rfl

-- The selected region is real RAM but the direct map ends at 512 GiB.
private def outside := config 2048 (2^39 - 8192)
example : Geometry.Suitable outside ∧ room outside ∧ ¬ covered outside ∧
    (selectedCursor outside).tail = 2^39 ∧ Input.descriptorCount outside = 0 ∧
    Input.kspacePC outside = loopPC := by decide +kernel

-- The prologue, static formatter, indirect call and cache miss share
-- existing logger code. Count each new instruction address only once.
example : Format.Console.kspaceCode.length = 259 ∧
    (Format.Console.kspaceCode.map Prod.fst).Nodup := by decide +kernel

namespace LocalSearch
open Kspace.Pool.Miss

-- Place one nonzero count at each possible order. Orders below 3 cannot
-- serve the request. Every usable nonempty list must leave the miss path.
private def fixture (nonempty : Nat) : State :=
  let r := (RegMap.set (fun _ => 0) 9 3).set 10 (KA.localPool + 8)
  ⟨r,(List.range 18).map (fun j => ⟨countPA j,8,nthByte (n := 8) (if nonempty = j then 1 else 0)⟩)⟩

private def schedule := Search.beginSearch ++ (List.replicate 14 Search.probe).flatten
private def follows (n : Nat) :=
  (Early.run Search.entry (fixture n) schedule Allocation.imageBank).map Prod.fst

set_option maxHeartbeats 12000000 in
example : schedule.length = 96 ∧ follows 18 = some Search.exitPC ∧
    ∀ j : Fin 18, follows j = (if j.val < 3 then some Search.exitPC else none) := by
  decide +kernel

end LocalSearch

example : Input.kspacePC bootConfig = Kspace.Pool.exitPC ∧
    Input.kspacePC big = Kspace.Pool.exitPC ∧
    Input.kspacePC giant = Kspace.Pool.exitPC ∧
    Metadata.Borrow.Mapping.Enough bootConfig ∧
    Metadata.Borrow.Mapping.demand bootConfig = 3 := by decide +kernel

-- An AP table can spill before the last low page is consumed.
private def splitPools : Pools.Cursors := ⟨⟨0xfffff000,0x100000000⟩,⟨0x100000000,0x100202000⟩⟩
example :
    let requests := Pools.AP.requests 514
    (splitPools.run requests).2.low.tail = 0x100000000 ∧
    (splitPools.run requests).2.high.tail = 0x100202000 ∧
    (splitPools.run requests).2.space = 0 ∧
    ((splitPools.run requests).1.take 3).map Pools.Cursors.Event.address =
      [some 0x100000000,some 0xfffff000,some 0x100002000] := by decide +kernel

-- A contiguous descriptor request can fail despite ample combined space.
private def fragmented : Pools.Cursors := ⟨⟨0x80292000,0x90000000⟩,⟨0x100000000,0x17fffe000⟩⟩
example : FrameMeta.bytesFor big.ram < fragmented.space ∧
    ((fragmented.run (Pools.AP.withDescriptors big)).1.map Pools.Cursors.Event.address) =
      [some 0x80292000,some 0x80293000,none] := by decide +kernel

end Tests.M0.Descriptors
