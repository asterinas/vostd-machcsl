import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Setup.Spec
import M0.Runtime.Metadata.Borrow.Segment.Stores

/-! Load the constants used to encode page table entries. The upper
mask comes from a sign-extended LUI followed by a logical right shift. -/
namespace M0.Runtime.Metadata.Borrow.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)
open PadIntegral (core)
open Capture (setupPC)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def initOps : List Instruction :=
  let p := setupPC
  [⟨p,p+2,.store .sd 2 18 8⟩,
   ⟨p+2,p+4,.core (.simple (.addi 20 0 0))⟩,
   ⟨p+4,p+6,.core (.simple (.addi 23 0 0xfff))⟩,
   ⟨p+6,p+10,.core (.simple (.slli 22 23 45))⟩,
   ⟨p+10,p+12,.core (.simple (.slli 23 23 47))⟩,
   ⟨p+12,p+16,.core (.simple (.lui 10 0xfff00))⟩,
   ⟨p+16,p+18,.core (.simple (.srli 10 10 8))⟩,
   ⟨p+18,p+20,.store .sd 2 10 88⟩,
   ⟨p+20,p+22,.core (.simple (.addi 25 0 1))⟩,
   ⟨p+22,p+26,.core (.simple (.slli 10 25 51))⟩,
   ⟨p+26,p+28,.store .sd 2 10 24⟩,
   ⟨p+28,p+30,.core (.simple (.lui 10 1))⟩,
   ⟨p+30,p+34,.core (.simple (.addi 11 10 0xfff))⟩,
   ⟨p+34,p+36,.store .sd 2 11 96⟩]

def initialized (r : RegMap) :=
  let a := (((r.set 20 0).set 23 (-1)).set 22 metaBase).set 23 direct
  let b := ((a.set 10 0xfffffffffff00000).set 10 ppnMask).set 25 1
  ((b.set 10 0x8000000000000).set 10 4096).set 11 4095

theorem init {r : RegMap} {m : Memory} (h : CanStore m (first r)) (rest : List Instruction) :
    execute imageBank setupPC ⟨r,m⟩ (initOps ++ rest) =
      execute imageBank (rv_next% setupPC [14]) ⟨initialized r,install m (first r)⟩ rest := by
  simp only [initOps,List.cons_append,List.nil_append]
  unfold first at h
  erw [Segment.save h,core 20 0,core 23 (-1),core 22 metaBase,core 23 direct,
    core 10 0xfffffffffff00000,core 10 ppnMask,Segment.save h.tail,
    core 25 1,core 10 0x8000000000000,Segment.save h.tail.tail,
    core 10 4096,core 11 4095,Segment.save h.tail.tail.tail]
  rfl

end M0.Runtime.Metadata.Borrow.Setup
