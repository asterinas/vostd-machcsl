import M0.Runtime.Format.Code
import M0.Runtime.Allocation.ToMeta
import M0.DeviceTree.Node.Rules

/-! The formatter saves the caller's return address and ten callee-saved
registers. The argument pointer is even, selecting the encoded format
path. The proof applies to arbitrary prior stack bytes and memory. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

def localSP := logSP - 0x70
def saved : List (BitVec 5) := [1,8,9,18,19,20,21,22,23,24,25]

def spill (r : RegMap) (xs : Bytes) : Bytes :=
  saved.zipIdx.foldl (fun st item =>
    write st (0x3d78 - 8 * item.2) 8 (r.get item.1)) xs

def regs (r : RegMap) :=
  ((((r.set 2 localSP).set 8 (logSP + 0x28)).set 9 (KA.roStart + 0x3798)).set 11 0).set 18
    (KA.serialPort + 2)

open Node (frame)

variable {b : BootConfig} {r : RegMap} {st : Bytes} {rest : Memory}

theorem save {i : Site} {ops : List Site} {pc : PAddr} (sp : PAddr) (rt : BitVec 5)
    (k : BitVec 12) (npc : PAddr) (off : Nat)
    (he : effective r 2 k = sp + BitVec.signExtend 64 k := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .store .sd 2 rt k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (hl : legal (sp + BitVec.signExtend 64 k) 8 Allocation.imageBank = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (sp + BitVec.signExtend 64 k)) 8 = true := by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset
      (physical (sp + BitVec.signExtend 64 k)) = off := by decide +kernel) :
    Early.run pc (frame r st rest) (i :: ops) Allocation.imageBank =
      Early.run npc (frame r (write st off 8 (r.get rt)) rest) ops Allocation.imageBank := by
  change (Span.mk initStackPA initStackSize st).covers _ 8 = true at hc
  change (Span.mk initStackPA initStackSize st).offset _ = off at ho
  unfold effective at he
  rw [Early.run,ite_eq_left hp,ha,hn]
  simp only [frame,Act.run,Store.run,Store.width,Store.value,withWord_eq,applyWord_eq,he,hl,
    ite_true,access,hc,Span.set,ho,Option.map_some,Option.bind_some]

/-- Replay the entire prologue including the branch at offset 0x22. -/
theorem prologue (sub : Allocation.imageBank.Within b.ram) (h : arguments r b) :
    extended.step b.ram KA.fmtWrite (frame r st rest) =
      some (tagPC,frame (regs r) (spill r st) rest) := by
  obtain ⟨_,sp,_,_,_,_,a0,a1,_,a3⟩ := h
  rw [entry_step]
  apply run_of_within sub
  let q := (((r.set 2 logSP).set 10 (KA.serialPort+2)).set 11 (KA.roStart+0x3798)).set 13 (logSP+0x28)
  have step : Early.run KA.fmtWrite (frame q st rest) entrySites Allocation.imageBank =
      some (tagPC,frame (regs q) (spill q st) rest) := by
    dsimp only [q,entrySites]
    rw [Node.core (KA.fmtWrite+2) 2 localSP,
      save localSP 1 0x68 (KA.fmtWrite + 4) 0x3d78,
      save localSP 8 0x60 (KA.fmtWrite + 6) 0x3d70,
      save localSP 9 0x58 (KA.fmtWrite + 8) 0x3d68,
      save localSP 18 0x50 (KA.fmtWrite + 10) 0x3d60,
      save localSP 19 0x48 (KA.fmtWrite + 12) 0x3d58,
      save localSP 20 0x40 (KA.fmtWrite + 14) 0x3d50,
      save localSP 21 0x38 (KA.fmtWrite + 16) 0x3d48,
      save localSP 22 0x30 (KA.fmtWrite + 18) 0x3d40,
      save localSP 23 0x28 (KA.fmtWrite + 20) 0x3d38,
      save localSP 24 0x20 (KA.fmtWrite + 22) 0x3d30,
      save localSP 25 0x18 (KA.fmtWrite + 24) 0x3d28]
    kernel_rfl
  dsimp only [q] at step
  rw [set_known _ _ _ sp,set_known _ _ _ a0,set_known _ _ _ a1,set_known _ _ _ a3] at step
  exact step

end M0.Runtime.Format
