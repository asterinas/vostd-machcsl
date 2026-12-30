import M0.Runtime.PadIntegral.Sites
import M0.Runtime.Format.Request
import M0.Runtime.Format.Epilogue.Spec
import M0.Runtime.Format.Unlock.Spec
import M0.Runtime.Metadata.Borrow.Writeback.Code
import M0.Runtime.Metadata.Borrow.Resume.Code
import M0.Runtime.Metadata.Borrow.Mapping.Code
import M0.Runtime.Metadata.Borrow.Leave.Code
import M0.Runtime.Metadata.Inventory.Code
import M0.Runtime.Metadata.Mark.Loop.Code
import M0.Runtime.Kspace.Cache.Enter.Code
import M0.Runtime.Kspace.Pool.Windows
import M0.Runtime.Kspace.Pool.Select.Code
import M0.Runtime.Kspace.Pool.Detach.Hart
import M0.Runtime.Kspace.Pool.LocalTake.Code
import M0.Runtime.Kspace.Pool.Balance.Reacquire.Code
import M0.Runtime.Kspace.Pool.Fallback.Spec
import M0.Runtime.Kspace.Pool.Choose.Spec
import M0.Runtime.Kspace.Pool.Reserve
import M0.Runtime.Kspace.Cache.Hit.Code
import M0.Runtime.Kspace.Table.Dispatch.Spec
import M0.Runtime.Kspace.Table.Boot.Additional
import M0.Runtime.Kspace.Table.Claim.Code
import M0.Runtime.Kspace.Table.Guard.Code
import M0.Runtime.Kspace.Table.Lock.Code
import M0.Runtime.Kspace.Table.AllocEntry.Code
import M0.Runtime.Kspace.Table.AllocEntry.Failure.Spec
import M0.Runtime.Kspace.Table.Leave.Code
import M0.Runtime.Kspace.Table.Cursor.New.Code
import M0.Runtime.Kspace.Table.Cursor.Find.Code
import M0.Runtime.Kspace.Table.Cursor.Lock.Code
import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Code
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Code
import M0.Runtime.Kspace.Table.Cursor.New.Return.Code
import M0.Runtime.Kspace.Table.DirectMap.Code
import M0.Runtime.Kspace.Table.DirectMap.Enter.Code
import M0.Runtime.Kspace.Table.DirectMap.Branch.Code
import M0.Runtime.Format.Inline.Code
import M0.Runtime.FrameAllocator.Begin.Code
import M0.Runtime.FrameAllocator.FirstLog.Code
import M0.Runtime.FrameAllocator.Chunk.Code
import M0.Runtime.FrameAllocator.PushChunk.More.Code
import M0.Runtime.FrameAllocator.ReturnAdd.Code
import M0.Runtime.FrameAllocator.Advance.Code
import M0.Runtime.Metadata.Mark.Jump

/-! Specialize the general output loop to the INFO slice at the
selected formatter request, using the exact post-replay memory. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped Iris
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

structure Message (img : Image) : Prop where
  second : Literal img (infoText+1) 1 0x4e
  third : Literal img (infoText+2) 1 0x46
  fourth : Literal img (infoText+3) 1 0x4f

def writerCode := Early.code writer ++ code
def borrowEntry := Early.code Metadata.Borrow.sites ++ (Metadata.Borrow.Guard.rows ++
  (Metadata.Borrow.Acquire.rows ++ Metadata.Borrow.Root.rows))
def afterWalk := Metadata.Borrow.Publish.rows ++ Metadata.Borrow.Resume.rows
def borrowCode := borrowEntry ++ (Metadata.Borrow.Writeback.allRows ++ afterWalk)
def inventoryCode := Metadata.Track.rows ++ (Metadata.Snapshot.rows ++
  (((Metadata.Inventory.rows ++ Metadata.Mark.Start.rows) ++ Metadata.Mark.Loop.fullRows) ++
   (FrameAllocator.Begin.rows ++ FrameAllocator.FirstLog.rows)))
def accountCode := Early.code FrameAllocator.Feed.sites ++ FrameAllocator.Add.rows
def allocatorCode := (accountCode ++ Early.code (FrameAllocator.Split.sites ++ FrameAllocator.Choose.sites)) ++
  (FrameAllocator.Lock.rows ++ FrameAllocator.Chunk.rows)
def insertionCode := (FrameAllocator.PushChunk.More.rows ++ Early.code FrameAllocator.Chunk.resume) ++
  FrameAllocator.ReturnAdd.rows ++ FrameAllocator.Advance.extraRows
def refillCode := Kspace.Pool.Fallback.rows ++ Kspace.Pool.Choose.rows
def tableCode := Kspace.Table.Dispatch.rows ++ (Kspace.Table.Claim.rows ++
  Kspace.Table.Clear.extra ++ Kspace.Table.Guard.extra ++ Kspace.Table.Lock.rows ++
  Kspace.Table.Enter.rows ++ Kspace.Table.AllocEntry.rows ++ Kspace.Table.Advance.allRows ++
  Kspace.Table.Leave.extra ++ Kspace.Table.AllocEntry.Failure.extra ++
  Kspace.Table.Cursor.extra ++ Kspace.Table.Cursor.New.rows ++ Kspace.Table.Cursor.Find.rows ++
  Kspace.Table.Cursor.Lock.extra ++ Kspace.Table.Cursor.Dfs.Root.recursive ++
  Kspace.Table.Cursor.Dfs.Decode.rows ++ Kspace.Table.Cursor.Dfs.Descend.extra ++
  Kspace.Table.Cursor.New.Pack.rows ++ Kspace.Table.Cursor.New.Return.rows ++
  Kspace.Table.Cursor.Copy.rows ++ Kspace.Table.DirectMap.rows ++
  Kspace.Table.DirectMap.Enter.rows ++ Kspace.Table.DirectMap.Check.rows ++
  Kspace.Table.DirectMap.Branch.rows)
def kspaceCode := Kspace.Table.Boot.boundaryRows ++ Kspace.Table.Boot.additional ++
  Kspace.Record.rows ++ Inline.rows ++ Kspace.Next.rows ++
  Kspace.Cache.Enter.rows ++ Kspace.Pool.rows ++ refillCode ++ Kspace.Cache.Hit.extra ++
  tableCode ++ Kspace.Pool.Select.extra ++ Kspace.Pool.Detach.Hart.rows ++
  Kspace.Pool.LocalTake.extra ++ Kspace.Pool.Balance.Unlocked.extra ++
  Kspace.Pool.Balance.Reacquire.extra ++ Kspace.Pool.reserve
def reservedCode := writerCode ++ (Early.code literalSites ++ (Early.code nextSites ++
  (Early.code innerPath ++ (Early.code rangePath ++
    (Early.code hexCode.sites ++ (Early.code integralPath ++ (Early.code finalPath ++ (Early.code Unlock.sites ++ (borrowCode ++ (Metadata.Borrow.Mapping.extra ++ (Metadata.Borrow.Leave.rows ++ (inventoryCode ++ (allocatorCode ++ (insertionCode ++ kspaceCode))))))))))))))
def program := toWriter.reserve reservedCode

structure Linked [Board] (img : Image) : Prop extends Input.OutputCode img where
  loop : ExtraCode img reservedCode
  info : Message img
  separator : Separator img
  tags : Tags img
  body : Body img
  flags : FlagBytes img
  digits : HexBytes img
  jumps : Metadata.Mark.Jump.ImageOK img

theorem Linked.checked [Board] {img : Image} (h : Linked img) :
    codeOK img writerCode = true ∧ codeOK img (Early.code literalSites) = true ∧
    codeOK img (Early.code nextSites) = true ∧ codeOK img (Early.code innerPath) = true ∧
    codeOK img (Early.code rangePath) = true ∧ codeOK img (Early.code hexCode.sites) = true ∧
    codeOK img (Early.code integralPath) = true ∧ codeOK img (Early.code finalPath) = true ∧
    codeOK img (Early.code Unlock.sites) = true ∧ codeOK img borrowCode = true ∧
    codeOK img Metadata.Borrow.Mapping.extra = true ∧ codeOK img Metadata.Borrow.Leave.rows = true ∧
    codeOK img inventoryCode = true ∧ codeOK img allocatorCode = true ∧
    codeOK img insertionCode = true ∧ codeOK img kspaceCode = true := by
  have ok := h.loop.instructions
  simpa only [reservedCode,codeOK_append,Bool.and_eq_true] using ok

theorem Linked.integralOK [Board] {img : Image} (h : Linked img) :
    codeOK img (Early.code integralPath) = true := h.checked.2.2.2.2.2.2.1

theorem Linked.finalOK [Board] {img : Image} (h : Linked img) :
    codeOK img (Early.code finalPath) = true := h.checked.2.2.2.2.2.2.2.1

theorem Linked.unlockOK [Board] {img : Image} (h : Linked img) :
    codeOK img (Early.code Unlock.sites) = true := h.checked.2.2.2.2.2.2.2.2.1

theorem Linked.borrowOK [Board] {img : Image} (h : Linked img) :
    codeOK img borrowCode = true := h.checked.2.2.2.2.2.2.2.2.2.1

theorem Linked.loopOK [Board] {img : Image} (h : Linked img) :
    codeOK img code = true := by
  have ok := h.checked.1
  rw [writerCode,codeOK_append,Bool.and_eq_true] at ok
  exact ok.2

theorem Linked.programCode [Board] {img : Image} (h : Linked img) :
    ProgramCode img program := h.toOutputCode.program.reserve h.loop

theorem message {img : Image} {m : Memory} (h : Message img) (ro : ReadOnly img m) :
    readable Allocation.imageBank m (infoText+4) (infoText+1) [0x4e,0x46,0x4f] := by
  simp only [readable]
  exact ⟨by decide +kernel,by decide +kernel,h.second.word ro,
    by decide +kernel,by decide +kernel,h.third.word ro,
    by decide +kernel,by decide +kernel,h.fourth.word ro,by decide +kernel⟩

theorem requestLive (r : RegMap) (d : LogFrame := .metadata) : Live returnPC (request r d) infoText (infoText+4) 0x49 := by
  constructor <;> kernel_rfl

theorem imageWithin [platform : Board] [BootWindow] : Allocation.imageBank.Within machine.ram :=
  ⟨BootWindow.covered.1,Nat.le_trans (show Allocation.imageBank.limit ≤ kernelWindow.limit by
    decide +kernel) BootWindow.covered.2⟩

theorem toPad [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {img : Image} {m : Memory} {xs : Bytes} (cpu : CPU) {c : MConf} (cfg : Config (GF := GF) c)
    (b : BootConfig) (r : RegMap) (v : PAddr) (st : Bytes)
    (data : HexBytes img) (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    path cpu c digitsPC ((frame (digitsRegs b r v) st m).own cpu) (Early.code hexCode.sites)
      hexLayout.pad (iprop(∃ q ds, ⌜LowerHex.Output hexLayout hexBuffer (digitsRegs b r v)
        (FrameMeta.trackedStart b) q ds⌝ ∗
        (frame q (LowerHex.deposit st hexBuffer.top ds) m).own cpu) : IProp GF) :=
  LowerHex.valid cpu cfg imageWithin hexLinked (hexValid data ro) (hexInput b r v) st

theorem sentRegs (r : RegMap) (v : PAddr) :
    let t := sent (request r) (infoText+4) v
    t.get 10 = 0 ∧ t.get 11 = v ∧ t.get 13 = infoText+4 ∧ t.get 2 = localSP ∧
    t.get 1 = returnPC := by
  dsimp only
  repeat' first | apply And.intro | kernel_rfl

theorem count : (entry.rows ++ route.rows).length = 95 ∧ advance.length = 2 ∧
    again.length = 2 ∧ done.length = 3 := by
  rw [List.length_append,entryCount,Format.count]
  exact ⟨rfl,rfl,rfl,rfl⟩

end M0.Runtime.Format.Console

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Mapped Iris Format

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem acceptedRequest {n : Nat}
    (hit : AtRequest img i.config (i.tailStart k img (i.handoffFile k)) n) :
    i.accepts k img Console.program (requestGoal n) = true := by
  obtain ⟨r,xs,m,_,_,run⟩ := hit
  unfold accepts Console.program
  rw [Replay.Program.executeCached_eq,Replay.Program.run_reserve,
    show (requestGoal n).blocks = n+2 by rfl,run]
  exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,request_observed n r _ _⟩

end M0.Runtime.Input
