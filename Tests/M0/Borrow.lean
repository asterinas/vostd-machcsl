import M0.Runtime.Metadata.Borrow.Link
import M0.Runtime.Metadata.Borrow.Guard.Link
import M0.Runtime.Metadata.Borrow.Acquire.Link
import M0.Runtime.Metadata.Borrow.Root.Link

/-! Exercise the decoded caller, borrower and guard together with a
relocated stack and CPU-local template. The spill region starts exactly
at the last save. Drop one doubleword to make the last store fail. -/
namespace Tests.M0.Borrow
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Metadata
open M0.Runtime.Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

private def sp : PAddr := 0xffffffff80230400
private def gp : PAddr := 0xffffffff80238000

private def args : RegMap :=
  let r : RegMap := fun i => BitVec.ofNat 64 (i.toNat + 100)
  (((r.set 2 sp).set 3 gp).set 9 0x401).set 11 0x81000000

private def stack (below : Nat) : Span :=
  ⟨physical sp - BitVec.ofNat 64 below,below+112,fun _ => 0xcc⟩

private def localSpan (x : BitVec 32) : Span :=
  ⟨physical (gp + (KA.preemptInfo - KA.cpuLocal)),8,write (fun _ => 0xab) 0 4 x⟩

private def replay (m : Memory) := do
  let (pc,s) ← Early.run Descriptor.exitPC ⟨args,m⟩ sites Allocation.imageBank
  guard (pc == guardPC)
  let (pc,s) ← Guard.status.run Allocation.imageBank s
  Early.run pc s Guard.body Allocation.imageBank

private def load (s : State) (v : PAddr) (n : Nat := 8) :=
  (access (physical v) n none s.mem).map Prod.fst

example :
    (replay [stack 104,localSpan 0x80000000]).map (fun (pc,s) =>
      ((pc,s.regs.get 1,s.regs.get 2,s.regs.get 8),
       (load s (sp+88),load s (sp+96),load s (sp+104)),
       (load s (sp+24),load s (sp+32),load s (sp+16)),
       (load s (sp-8),load s (sp-16),load s (sp-104)),
       load s (gp + (KA.preemptInfo - KA.cpuLocal)))) =
      some ((guardReturn,guardReturn,sp-224,sp+88),
        (some (sp+24),some (sp+32),some (sp+16)),
        (some 0x401,some 0x81000000,some 0xcccccccccccccccc),
        (some returnPC,some 108,some 127),some 0xabababab80000001) := by kernel_rfl

example :
    (replay [stack 104,localSpan 0xffffffff]).bind (fun (_,s) => load s (gp + (KA.preemptInfo - KA.cpuLocal)) 4) =
      some 0 := by kernel_rfl

example : (replay [stack 96,localSpan 0]).isNone = true := by kernel_rfl
example : (replay [stack 104]).isNone = true := by kernel_rfl

private def first (word : BitVec 32) (dismiss : BitVec 8) (tag : BitVec 64) := do
  let m := [stack 104,localSpan 0x80000000,
    ⟨physical (gp + (KA.bootDismissed - KA.cpuLocal)),1,fun _ => dismiss⟩,
    ⟨KA.highPA KA.bootTable,16,write (write (fun _ => 0xcc) 0 4 word) 8 8 tag⟩]
  let (pc,s) ← replay m
  let (pc,s) ← Early.run pc s Acquire.setup Allocation.imageBank
  guard (pc == Acquire.amoPC)
  let (pc,s) ← Acquire.acquire.run s
  let (pc,s) ← Early.run pc s Acquire.test Allocation.imageBank
  guard (pc == Acquire.checkPC)
  let (pc,s) ← Acquire.status.run Allocation.imageBank s
  let (pc,s) ← Early.run pc s Acquire.inspect Allocation.imageBank
  guard (pc == Acquire.initPC)
  -- The SATP value supplied here is proved from Config by Root.readback.
  Early.run (pc+4) (s.set 10 Root.satp) Root.body Allocation.imageBank

example :
    (first 0 0 0).map (fun (pc,s) =>
      ((pc,s.regs.get 1,s.regs.get 10,s.regs.get 11),
       (s.regs.get 8,s.regs.get 18,load s (Acquire.table+8),load s (Acquire.table+16)))) =
      some ((KA.bootDfs,(rv_pc% KA.bootBorrow [102]),KA.rootPageTable,4),
        (sp+88,Acquire.table,some 0xcccccccc00000001,some 0)) := by kernel_rfl

-- Contention, a dismissed CPU and an already initialized table all
-- fall outside this first-borrow path.
example : (first 1 0 0).isNone = true := by kernel_rfl
example : (first 0 1 0).isNone = true := by kernel_rfl
example : (first 0 0 1).isNone = true := by kernel_rfl

end Tests.M0.Borrow
