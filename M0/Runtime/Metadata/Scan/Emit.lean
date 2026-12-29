import M0.Code.Advance
import M0.Runtime.Metadata.Scan.Stage
import M0.Runtime.Metadata.SegmentCall

/-! Save the remaining candidate and construct the arguments for
Segment::from_unused. The empty route only updates iterator state. -/
namespace M0.Runtime.Metadata.Scan
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (move)
open Steps (addi sub)

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

def retain := save.drop 6

def retainOps : List Instruction :=
  let p := rv_next% savePC [6]
  [⟨p,p+2,.store .sd 2 27 0xc8⟩,
   ⟨p+2,p+4,.core (.simple (.add 25 0 10))⟩,
   ⟨p+4,p+6,.core (.simple (.add 26 0 13))⟩]

theorem retainDecoded : retain.map Site.instruction = retainOps := by kernel_rfl

def saveOps : List Instruction :=
  let p := savePC
  stageOps p ++
  ⟨p+8,p+12,.core (.simple (.sub 24 0 16))⟩ ::
  ⟨p+12,p+16,.core (.simple (.addi 27 14 0x10))⟩ :: retainOps

theorem saveDecoded : save.map Site.instruction = saveOps := by kernel_rfl
theorem emptyDecoded : empty.map Site.instruction = stageOps exhaustedPC ++ [] := by kernel_rfl

def callOps := SegmentCall.ops callPC 0xe0 .early

theorem callDecoded : call.map Site.instruction = callOps := by kernel_rfl

def prepared (m : Model) (i : Item) (s : State) : State :=
  let r := (s.regs.set 24 i.pool.next).set 27 (i.pool.index+16)
  ⟨(r.set 25 (m.right i.pool).hi).set 26 (m.right i.pool).lo,
    put (physical (metaSP+200)) 8 (i.pool.index+16) (install s.mem (locals m i.pool))⟩

abbrev invoked := SegmentCall.invoked (metaSP+224) returnPC

variable {m : Model} {i : Item} {k : Pool} {s : State}

def retained (s : State) (slot lo hi : PAddr) : State :=
  ⟨(s.regs.set 25 hi).set 26 lo,put (physical (metaSP+200)) 8 slot s.mem⟩

theorem retainStep {slot lo hi : PAddr} (space : Walk.StackSpace s.mem)
    (sp : s.regs.get 2 = metaSP) (ptr : s.regs.get 27 = slot)
    (start : s.regs.get 13 = lo) (stop : s.regs.get 10 = hi) :
    Instruction.execute imageBank (rv_next% savePC [6]) s retainOps = some (callPC,retained s slot lo hi) := by
  have ready := StackStores.ready [(metaSP+200,slot)] space
  unfold retainOps
  erw [Segment.save ready (congrArg (·+200) sp) (by exact ptr),move hi (by exact stop),
    move lo (by exact start)]
  rfl

theorem retainPost {mem : Memory} (slot : PAddr) (h : Pending m k mem) :
    Edit mem (put (physical (metaSP+200)) 8 slot mem) ∧
    Pending m k (put (physical (metaSP+200)) 8 slot mem) := by
  have edit := Writes.store mem (physical (metaSP+200)) 8 slot
  exact ⟨edit.widen (by decide +kernel) (by decide +kernel),
    ⟨h.start.1,edit.keep h.start.2 (by decide +kernel)⟩,
    ⟨h.stop.1,edit.keep h.stop.2 (by decide +kernel)⟩⟩

theorem saveRun (h : Choice m i s) (inputs : Inputs m s.mem) :
    Early.run savePC s save imageBank = some (callPC,prepared m i s) := by
  have negate : s.regs.get 0 - s.regs.get 16 = i.pool.next := by
    change 0#64 - s.regs.get 16 = _
    rw [h.count]
    cases i.pool <;> decide +kernel
  have stack : Walk.StackSpace (install s.mem (locals m i.pool)) :=
    fun hit => (installed _ _).has (inputs.space hit)
  apply Instruction.link saveDecoded
  unfold saveOps
  erw [h.toPair.stageAt savePC inputs,sub i.pool.next (by exact negate),
    addi (i.pool.index+16) (congrArg (·+16) h.ptr)]
  exact retainStep (s := ⟨(s.regs.set 24 i.pool.next).set 27 (i.pool.index+16),
      install s.mem (locals m i.pool)⟩) stack h.sp rfl h.lastStart h.lastStop

theorem savePost (h : Choice m i s) (inputs : Inputs m s.mem) :
    Progress s (prepared m i s) ∧ Prepared m i (prepared m i s) := by
  have before := StackStores.footprint s.mem (locals m i.pool) scratch 112
  obtain ⟨after,pending⟩ := retainPost (i.pool.index+16) (staged i.pool inputs)
  exact ⟨⟨before.trans after,rfl,rfl,rfl⟩,⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩,
    rfl,h.side,h.lo,h.hi,h.valid,pending⟩

theorem callRun (h : Prepared m i s) :
    Early.run callPC s call imageBank = some (Claim.fromUnused,invoked s) :=
  SegmentCall.run callPC (metaSP+224) returnPC .early 0xe0 h.sp callDecoded

theorem callPost (h : Prepared m i s) :
    Progress s (invoked s) ∧ Called m i (invoked s) :=
  ⟨⟨.refl ..,rfl,rfl,rfl⟩,⟨⟨h.sp,h.pools,h.buffer,h.cap,h.first,h.last⟩,
    h.offset,h.side,h.lo,h.hi,h.valid,h.pending⟩,rfl,rfl⟩

theorem emit (h : Choice m i s) (inputs : Inputs m s.mem) :
    ∃ t, Route finish savePC s Claim.fromUnused t ∧ Progress s t ∧ Called m i t := by
  obtain ⟨step,ok⟩ := savePost h inputs
  obtain ⟨last,done⟩ := callPost ok
  exact ⟨_,(Route.exactRun (saveRun h inputs)).append (.exactRun (callRun ok)),
    step.trans last,done⟩

theorem emptyRun (h : Pair m k s) (inputs : Inputs m s.mem) :
    ∃ t, Route empty exhaustedPC s emptyPC t ∧ Progress s t ∧ Constants t.regs := by
  have run := Instruction.link emptyDecoded (h.stageAt exhaustedPC inputs [] |>.trans
    (show _ = some (emptyPC,⟨s.regs,install s.mem (locals m k)⟩) from rfl))
  exact ⟨_,.exactRun run,⟨StackStores.footprint _ (locals m k) scratch 112,rfl,rfl,rfl⟩,
    h.toConstants⟩

end M0.Runtime.Metadata.Scan
