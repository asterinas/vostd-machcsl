import M0.Runtime.Format.Code
import M0.Runtime.FrameAllocator.WriteLog.Code
import M0.Runtime.Format.Slots
import M0.Runtime.Allocation.ToMeta
import M0.DeviceTree.Node.Rules

/-! The formatter saves the caller's return address and ten callee-saved
registers. The argument pointer is even, selecting the encoded format
path. The proof applies to arbitrary prior stack bytes and memory. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

/-- The logger receives compiled argument arrays or inline strings. Offsets are
measured from the incoming stack pointer of the outer formatter. -/
inductive LogFrame where
  | metadata
  | allocator
  | kspace

def LogFrame.caller : LogFrame → PAddr
  | .metadata => logSP
  | .allocator => FrameAllocator.WriteLog.Place.stack .allocator
  | .kspace => FrameAllocator.WriteLog.Place.stack .kspace

/-- Keep the offset symbolic until the caller is selected. Expanding
physical-address arithmetic under nested stack writes can otherwise
force reduction of every frame while the caller is still unknown. -/
def LogFrame.top : LogFrame → Nat
  | .metadata => (physical logSP).toNat - initStackPA.toNat
  | .allocator => FrameAllocator.WriteLog.Place.top .allocator
  | .kspace => FrameAllocator.WriteLog.Place.top .kspace

theorem LogFrame.address (d : LogFrame) : initStackPA.toNat + d.top = (physical d.caller).toNat := by
  cases d with
  | metadata => decide +kernel
  | allocator => exact FrameAllocator.WriteLog.Place.address .allocator
  | kspace => exact FrameAllocator.WriteLog.Place.address .kspace

def localSP (d : LogFrame := .metadata) := d.caller - 0x70
def saved : List (BitVec 5) := [1,8,9,18,19,20,21,22,23,24,25]

def LogFrame.array : LogFrame → PAddr
  | .metadata => Metadata.argArray
  | .allocator => FrameAllocator.Take.stack + FrameAllocator.Feed.Log.argOffset
  | .kspace => Kspace.Record.len

/-- Only the first two callers pass a compiled address range to the nested formatter. -/
inductive LogSite where
  | metadata
  | allocator

def LogSite.frame : LogSite → LogFrame
  | .metadata => .metadata
  | .allocator => .allocator

instance : Coe LogSite LogFrame := ⟨LogSite.frame⟩

abbrev LogSite.array (d : LogSite) := d.frame.array
abbrev LogSite.caller (d : LogSite) := d.frame.caller
abbrev LogSite.top (d : LogSite) := d.frame.top
theorem LogSite.address (d : LogSite) : initStackPA.toNat + d.top = (physical d.caller).toNat :=
  d.frame.address

inductive Layer where
  | outer
  | inner

def Layer.caller (d : LogFrame) : Layer → PAddr
  | .outer => d.caller
  | .inner => localSP d

def Layer.first : Layer → Nat
  | .outer => 0
  | .inner => 14

def Layer.args (d : LogFrame) : Layer → PAddr
  | .outer => d.caller + 0x28
  | .inner => d.array

def Layer.sp (d : LogFrame) (l : Layer) := l.caller d - 0x70

def Layer.spill (d : LogFrame) (l : Layer) (r : RegMap) (xs : Bytes) :=
  Spill.pushAll d.top r xs saved l.first

def Layer.inline : Layer → LogFrame → Bool
  | .inner,.kspace => true
  | _,_ => false

def Layer.dest (d : LogFrame) (l : Layer) :=
  if l.inline d then inlinePC else tagPC

def Layer.regs (d : LogFrame) (l : Layer) (r : RegMap) :=
  ((((r.set 2 (l.sp d)).set 8 (l.args d)).set 9 FrameMeta.logWriter).set 11 (if l.inline d then 1 else 0)).set 18
    (KA.serialPort + 2)

def spill (r : RegMap) (xs : Bytes) (d : LogFrame := .metadata) := Layer.spill d .outer r xs
def regs (r : RegMap) (d : LogFrame := .metadata) := Layer.regs d .outer r

open Node (frame)

variable {b : BootConfig} {r : RegMap} {st : Bytes} {rest : Memory}

theorem save {i : Site} {ops : List Site} {pc : PAddr} (sp : PAddr) (rt : BitVec 5)
    (k : BitVec 12) (npc : PAddr) (off : Nat)
    (he : effective r 2 k = sp + BitVec.signExtend 64 k := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .store .sd 2 rt k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (hl : legal (sp + BitVec.signExtend 64 k) 8 Allocation.imageBank = true := by first | decide +kernel | cases ‹LogFrame› <;> decide +kernel | cases ‹LogSite› <;> decide +kernel | cases ‹LogFrame› <;> cases ‹Layer› <;> decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (sp + BitVec.signExtend 64 k)) 8 = true := by first | decide +kernel | cases ‹LogFrame› <;> decide +kernel | cases ‹LogSite› <;> decide +kernel | cases ‹LogFrame› <;> cases ‹Layer› <;> decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset
      (physical (sp + BitVec.signExtend 64 k)) = off := by first | decide +kernel | cases ‹LogFrame› <;> decide +kernel | cases ‹LogSite› <;> decide +kernel | cases ‹LogFrame› <;> cases ‹Layer› <;> decide +kernel) :
    Early.run pc (frame r st rest) (i :: ops) Allocation.imageBank =
      Early.run npc (frame r (write st off 8 (r.get rt)) rest) ops Allocation.imageBank := by
  change (Span.mk initStackPA initStackSize st).covers _ 8 = true at hc
  change (Span.mk initStackPA initStackSize st).offset _ = off at ho
  unfold effective at he
  rw [Early.run,ite_eq_left hp,ha,hn]
  simp only [frame,Act.run,Store.run,Store.width,Store.value,withWord_eq,applyWord_eq,he,hl,
    ite_true,access,hc,Span.set,ho,Option.map_some,Option.bind_some]

theorem Layer.run (d : LogFrame) (l : Layer) (sp : r.get 2 = (l.caller d))
    (a0 : r.get 10 = KA.serialPort+2) (a1 : r.get 11 = FrameMeta.logWriter)
    (a3 : r.get 13 = l.args d) :
    Early.run KA.fmtWrite (frame r st rest) entrySites Allocation.imageBank =
      some (l.dest d,frame (l.regs d r) (l.spill d r st) rest) := by
  let q := (((r.set 2 (l.caller d)).set 10 (KA.serialPort+2)).set 11 FrameMeta.logWriter).set 13 (l.args d)
  have step : Early.run KA.fmtWrite (frame q st rest) entrySites Allocation.imageBank =
      some (l.dest d,frame (l.regs d q) (l.spill d q st) rest) := by
    dsimp only [q,entrySites]
    rw [Node.core (rv_pc% KA.fmtWrite [1]) 2 (l.sp d) (ok := by intro; cases d <;> cases l <;> kernel_rfl),
      save (l.sp d) 1 0x68 (rv_pc% KA.fmtWrite [2]) (d.top - 8*l.first - 0x8),
      save (l.sp d) 8 0x60 (rv_pc% KA.fmtWrite [3]) (d.top - 8*l.first - 0x10),
      save (l.sp d) 9 0x58 (rv_pc% KA.fmtWrite [4]) (d.top - 8*l.first - 0x18),
      save (l.sp d) 18 0x50 (rv_pc% KA.fmtWrite [5]) (d.top - 8*l.first - 0x20),
      save (l.sp d) 19 0x48 (rv_pc% KA.fmtWrite [6]) (d.top - 8*l.first - 0x28),
      save (l.sp d) 20 0x40 (rv_pc% KA.fmtWrite [7]) (d.top - 8*l.first - 0x30),
      save (l.sp d) 21 0x38 (rv_pc% KA.fmtWrite [8]) (d.top - 8*l.first - 0x38),
      save (l.sp d) 22 0x30 (rv_pc% KA.fmtWrite [9]) (d.top - 8*l.first - 0x40),
      save (l.sp d) 23 0x28 (rv_pc% KA.fmtWrite [10]) (d.top - 8*l.first - 0x48),
      save (l.sp d) 24 0x20 (rv_pc% KA.fmtWrite [11]) (d.top - 8*l.first - 0x50),
      save (l.sp d) 25 0x18 (rv_pc% KA.fmtWrite [12]) (d.top - 8*l.first - 0x58)]
    cases d <;> cases l <;> kernel_rfl
  dsimp only [q] at step
  rw [set_known _ _ _ sp,set_known _ _ _ a0,set_known _ _ _ a1,set_known _ _ _ a3] at step
  exact step

theorem runEntry (d : LogFrame) (sp : r.get 2 = d.caller)
    (a0 : r.get 10 = KA.serialPort+2) (a1 : r.get 11 = FrameMeta.logWriter)
    (a3 : r.get 13 = d.caller+0x28) :
    Early.run KA.fmtWrite (frame r st rest) entrySites Allocation.imageBank =
      some (tagPC,frame (regs r d) (spill r st d) rest) :=
  Layer.run d .outer sp a0 a1 a3

/-- Replay the entire prologue including the branch at offset 0x22. -/
theorem prologue (sub : Allocation.imageBank.Within b.ram) (h : arguments r b) :
    extended.step b.ram KA.fmtWrite (frame r st rest) =
      some (tagPC,frame (regs r) (spill r st) rest) := by
  obtain ⟨_,sp,_,_,_,_,a0,a1,_,a3⟩ := h
  rw [entry_step]
  apply run_of_within sub
  exact runEntry .metadata sp a0 a1 a3

end M0.Runtime.Format
