import M0.Code.Advance
import M0.Runtime.Metadata.Track.Spec
import M0.Runtime.Metadata.StackStores
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

namespace M0.Runtime.Metadata.Track
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (Read load branch core)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

def sitesOps : List Instruction :=
  let p := Borrow.returnPC
  [⟨p,p+4,.core (.simple (.branch .BNE 10 0 0x526))⟩,
   ⟨p+4,p+6,.load .ld 10 2 0x10⟩,
   ⟨p+6,p+10,.core (.simple (.auipc 9 (PcRel.hi20 (p+6) KA.minPaddr)))⟩,
   ⟨p+10,p+14,.core (.simple (.auipc 11 (PcRel.hi20 (p+10) KA.maxPaddr)))⟩,
   ⟨p+14,p+18,.store .sd 9 10 startOffset⟩,
   ⟨p+18,p+22,.store .sd 11 18 limitOffset⟩,
   ⟨p+22,p+24,.load .ld 10 2 0x18⟩,
   ⟨p+24,p+26,.load .ld 11 2 0x20⟩,
   ⟨p+26,p+28,.core (.simple (.slli 10 10 0xc))⟩,
   ⟨p+28,p+32,.core (.simple (.auipc 12 (PcRel.hi20 (p+28) KA.allocator)))⟩,
   ⟨p+32,p+34,.core (.simple (.add 10 10 11))⟩,
   ⟨p+34,p+36,.store .sd 2 11 0x28⟩,
   ⟨p+36,p+38,.store .sd 2 10 0x30⟩,
   ⟨p+38,p+42,.core (.simple (.addi 10 12 (PcRel.lo12 (p+28) KA.allocator)))⟩,
   ⟨p+42,p+44,.core (.simple (.addi 11 0 0x1))⟩]

theorem sitesDecoded : sites.map Site.instruction = sitesOps := by kernel_rfl

def publish (m : Memory) (d : Region) :=
  put trackingPA 8 d.limit (put trackingStartPA 8 d.start m)

def spills (d : Region) : Stores := [(metaSP+40,d.base),(metaSP+48,d.stop)]

def result (r : RegMap) (d : Region) :=
  let p := Borrow.returnPC
  let x := ((r.set 10 d.start).set 9 startBase).set 11 limitBase
  let y := ((x.set 10 d.pages).set 11 d.base).set 10 (d.pages <<< 12)
  (((y.set 12 (PcRel.upper (p+28) KA.allocator)).set 10 d.stop).set 10 KA.allocator).set 11 1

variable {s : State} {d : Region}

theorem footprint (m : Memory) (d : Region) : Shape m (publish m d) :=
  (Shape.put m trackingStartPA 8 d.start).trans (Shape.put _ trackingPA 8 d.limit)

private theorem slots (h : Ready s d) : CanStore (publish s.mem d) (spills d) :=
  StackStores.ready _ (fun hit => (footprint s.mem d).has (h.space hit))

private theorem executeAll (h : Ready s d) :
    Instruction.execute imageBank Borrow.returnPC s sitesOps =
      some (exitPC,⟨result s.regs d,install (publish s.mem d) (spills d)⟩) := by
  have startAddr : startBase + BitVec.signExtend 64 startOffset =
      KA.minPaddr := by decide +kernel
  have endAddr : limitBase + BitVec.signExtend 64 limitOffset =
      KA.maxPaddr := by decide +kernel
  have written {a v} (old : Report.Word s.mem a 8 v)
      (lo : apart trackingStartPA 8 a 8 := by decide +kernel)
      (hi : apart trackingPA 8 a 8 := by decide +kernel) :
      Report.Word (publish s.mem d) a 8 v := other (other old lo _) hi _
  have count : Read imageBank (publish s.mem d) (metaSP+24) 8 d.pages :=
    ⟨h.pages.1,written h.pages.2⟩
  have base : Read imageBank (publish s.mem d) (metaSP+32) 8 d.base :=
    ⟨h.base.1,written h.base.2⟩
  have space := slots h
  unfold spills at space
  unfold sitesOps
  erw [branch (dest := (rv_next% Borrow.returnPC [449])) false (by decide +kernel)
      (by rw [h.returned]; rfl) (by rfl),
    load (op := .ld) (x := d.start) h.start (congrArg (·+16) h.sp),
    core 9 (startBase),core 11 (limitBase),
    Segment.store (op := .sd) (va := KA.minPaddr) (by decide +kernel)
      h.lower d.start (by exact startAddr),
    Segment.store (op := .sd) (va := KA.maxPaddr) (by decide +kernel)
      (h.upper.put _ _ _) d.limit (by exact endAddr) (by exact h.limit),
    load (op := .ld) (x := d.pages) count (congrArg (·+24) h.sp),
    load (op := .ld) (x := d.base) base (congrArg (·+32) h.sp),
    Segment.shl (d.pages <<< 12),core 12 (PcRel.upper (rv_next% Borrow.returnPC [9]) KA.allocator),
    Segment.add d.stop,Segment.save space (congrArg (·+40) h.sp),
    Segment.save space.tail (congrArg (·+48) h.sp),
    core 10 KA.allocator,PadIntegral.literal 1]
  rfl

theorem run (h : Ready s d) :
    ∃ t, Early.run Borrow.returnPC s sites imageBank = some (exitPC,t) ∧ Post s t d := by
  have w := StackStores.footprint (publish s.mem d) (spills d) (physical (metaSP+40)) 16
  have sep : ((spills d).map Prod.fst).Pairwise Borrow.disjoint := by
    change [metaSP+40,metaSP+48].Pairwise Borrow.disjoint
    decide +kernel
  refine ⟨_,Instruction.link sitesDecoded (executeAll h),h.sp,rfl,rfl,rfl,?_,?_,?_,
    fun hit => w.has ((footprint s.mem d).has (h.space hit)),_,_,
    Writes.store _ trackingStartPA 8 d.start,Writes.store _ trackingPA 8 d.limit,w⟩
  · intro i hi
    simp at hi
    simp [result,RegMap.get,RegMap.set,hi]
  · exact ⟨w.keep (other (same h.lower d.start) (by decide +kernel) d.limit)
      (by decide +kernel),w.keep (same (h.upper.put _ _ _) d.limit) (by decide +kernel)⟩
  exact ⟨StackStores.read (slots h) sep 0 _ _,StackStores.read (slots h) sep 1 _ _⟩

end M0.Runtime.Metadata.Track
