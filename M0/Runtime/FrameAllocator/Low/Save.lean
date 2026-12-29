import M0.Runtime.FrameAllocator.Low.Clamp
import M0.Runtime.Metadata.StackStores

/-! Build the nested iterator. Four endpoints in the low split
buffer are available to later loads, with the right endpoints
also held in s2 and s8. -/
namespace M0.Runtime.FrameAllocator.Low
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow M0.Regions.Normalize
open PadIntegral (literal move)
open Take (stack)
open Scan (Interval)

set_option maxHeartbeats 1750000
set_option maxRecDepth 65536

def slots : Saves :=
  [(0,312),(30,320),(10,328),(12,336),(0,136),(0,192),(0,248),(5,304),
   (18,344),(24,352),(31,360)]

def saveOps : List Instruction :=
  let p := savePC
  [⟨p,p+2,.core (.simple (.addi 19 0 0))⟩,
   ⟨p+2,p+4,.core (.simple (.addi 20 0 0))⟩,
   ⟨p+4,p+6,.core (.simple (.addi 23 0 0))⟩,
   ⟨p+6,p+8,.core (.simple (.addi 22 0 0))⟩,
   ⟨p+8,p+10,.core (.simple (.addi 16 0 0))⟩] ++
  (storeOps (p+10) slots ++
   [⟨p+32,p+34,.core (.simple (.add 8 0 15))⟩,
    ⟨p+34,p+36,.core (.simple (.add 15 0 11))⟩])

theorem saveDecoded : save.map Site.instruction = saveOps := by kernel_rfl

def reset (r : RegMap) :=
  ((((r.set 19 0).set 20 0).set 23 0).set 22 0).set 16 0

def before (r : RegMap) := ((reset r).set 8 (r.get 15)).set 15 (r.get 11)

def writes (p : Pair) : Stores :=
  [(stack+312,0),(stack+320,2),(stack+328,p.left.lo),(stack+336,p.left.hi),
   (stack+136,0),(stack+192,0),(stack+248,0),(stack+304,stack+48),
   (stack+344,p.right.lo),(stack+352,p.right.hi),(stack+360,stack+64)]

variable {s : State} {n j : Nat} {p : Pair}

theorem layout (h : Split n j p s) : assignments (reset s.regs) slots = writes p := by
  let r := s.regs
  change [(r.get 2+312,0),(r.get 2+320,r.get 30),(r.get 2+328,r.get 10),
    (r.get 2+336,r.get 12),(r.get 2+136,0),(r.get 2+192,0),(r.get 2+248,0),
    (r.get 2+304,r.get 5),(r.get 2+344,r.get 18),(r.get 2+352,r.get 24),(r.get 2+360,r.get 31)]
      = writes p
  unfold r
  rw [h.regs.sp,h.regs.two,h.start,h.stop,h.regs.high,h.rightLo,h.rightHi,h.regs.empty]
  rfl

theorem send (h : Split n j p s) (space : Walk.StackSpace s.mem) :
    Early.run savePC s save imageBank = some (exitPC,⟨before s.regs,install s.mem (writes p)⟩) := by
  have slots := StackStores.ready (writes p) space
  rw [← layout h] at slots ⊢
  apply Instruction.link saveDecoded
  simp only [saveOps,List.cons_append,List.nil_append]
  erw [literal 0,literal 0,literal 0,literal 0,literal 0,push slots,
    move (s.regs.get 15),move (s.regs.get 11)]
  rfl

theorem buffered {m : Memory} (h : CanStore m (writes p)) :
    Buffered (install m (writes p)) (stack+328) p := by
  have sep : ((writes p).map Prod.fst).Pairwise Borrow.disjoint := by
    change [stack+312,stack+320,stack+328,stack+336,stack+136,stack+192,stack+248,
      stack+304,stack+344,stack+352,stack+360].Pairwise Borrow.disjoint
    decide +kernel
  exact ⟨StackStores.read h sep 2 _ _,StackStores.read h sep 3 _ _,
    StackStores.read h sep 8 _ _,StackStores.read h sep 9 _ _⟩

theorem afterSend (h : Split n j p s) (space : Walk.StackSpace s.mem) :
    Post n j p s ⟨before s.regs,install s.mem (writes p)⟩ := by
  obtain ⟨⟨sp,limit,high,third,second,first,usable,two,tail,level⟩,ptr⟩ := h.regs
  exact ⟨⟨⟨⟨sp,limit,high,third,second,first,usable,two,tail,level⟩,ptr⟩,
    buffered (StackStores.ready _ space),h.rightLo,h.rightHi,rfl,rfl,rfl⟩,rfl,
    StackStores.footprint s.mem (writes p) scratchPA 288⟩

end M0.Runtime.FrameAllocator.Low
