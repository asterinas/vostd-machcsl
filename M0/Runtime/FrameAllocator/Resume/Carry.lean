import M0.Runtime.FrameAllocator.Resume.Spec

/-! The logging prelude writes an index and its own argument
record. Its stores avoid every other slot needed to resume.
Only the listed ABI registers and words must survive a callback. -/
namespace M0.Runtime.FrameAllocator.Resume
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools
open Scan (Interval)
open FrameAllocator.Iterator (Item nested)
open Take (stack)
open PadIntegral (Read)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

def regs : List (BitVec 5) := [2,8,9,18,22,23,24,25,26,27]
def slots : List PAddr := [stack+48,stack+56,stack+64,stack+72,stack+120,stack+128,
  stack+216,stack+216+8,stack+216+16,stack+216+24,
  stack+328,stack+328+8,stack+328+16,stack+328+24]

variable {n j : Nat} {p : Pair} {d : Interval} {x : Item} {s t : State}
    {m u : Memory} {r r' : RegMap} {lo hi : PAddr}

theorem Saved.keep (h : Saved n j p d x r)
    (eq : ∀ k ∈ Resume.regs, r'.get k = r.get k) : Saved n j p d x r' := by
  have same (k : BitVec 5) (hit : k ∈ Resume.regs := by decide) := eq k hit
  exact ⟨(same 2).trans h.sp,(same 8).trans h.index,(same 9).trans h.limit,
    (same 18).trans h.lo,(same 22).trans h.active,(same 23).trans h.outer,
    (same 24).trans h.hi,(same 25).trans h.ptr,(same 26).trans h.rightLo,(same 27).trans h.rightHi⟩

def Hold (m u : Memory) : Prop :=
  ∀ {a v : PAddr}, a ∈ slots → Word m (physical a) 8 v → Word u (physical a) 8 v

private theorem protect (copy : Hold m u) (resume : Word u (physical (stack+8)) 8 1)
    (exclude : Iterator.Exclusions m d)
    (nextLo : Read imageBank m (stack+120) 8 0)
    (nextHi : Read imageBank m (stack+128) 8 0)
    (hi : Buffered m (stack+216) (nested p d x.outer)) (lo : Buffered m (stack+328) p) :
    Spilled p d x u := by
  have keep {a v : PAddr} (word : Read imageBank m a 8 v) (live : a ∈ slots := by decide +kernel) :
      Read imageBank u a 8 v := ⟨word.1,copy live word.2⟩
  exact ⟨⟨by decide +kernel,resume⟩,⟨keep exclude.lower,keep exclude.upper,
    keep exclude.empty.lo,keep exclude.empty.hi⟩,keep nextLo,keep nextHi,
    ⟨keep hi.start,keep hi.stop,keep hi.third,keep hi.last⟩,
    ⟨keep lo.start,keep lo.stop,keep lo.third,keep lo.last⟩⟩

theorem Ready.keep (h : Ready n j p d x s)
    (reg : ∀ k ∈ Resume.regs, t.regs.get k = s.regs.get k)
    (copy : ∀ {a v : PAddr}, a ∈ ((stack+8) :: slots) → Word s.mem (physical a) 8 v →
      Word t.mem (physical a) 8 v) (space : Walk.StackSpace t.mem) :
    Ready n j p d x t := by
  have old := h.spilled
  exact ⟨h.regs.keep reg,protect (fun hit => copy (List.mem_cons_of_mem _ hit))
    (copy List.mem_cons_self old.resume.2) old.exclude old.nextLo old.nextHi old.hi old.lo,space⟩

theorem log (args : Iterator.Arguments n j p d x s) (exclude : Iterator.Exclusions s.mem d)
    (post : Feed.Log.Post s t lo hi) : Ready n j p d x t := by
  have regs : Saved n j p d x s.regs := ⟨args.regs.sp,args.index,args.regs.limit,args.lo,
    args.active,args.outer,args.hi,args.regs.nextRow,args.rightLo,args.rightHi⟩
  have restored := post.saved.resume
  rw [args.resume] at restored
  refine ⟨regs.keep ?_,protect ?_ restored exclude args.nextLo args.nextHi args.buffered args.stored,
    post.space⟩
  · intro i hi
    exact post.keeps i (List.all_eq_true.mp
      (show Resume.regs.all (fun k => decide (k ∉ [1,10,11,12,13])) = true from by decide) i hi
        |> of_decide_eq_true)
  intro a v ha word
  have safe : slots.all (fun addr => decide (
      apart (physical (stack+8)) 8 (physical addr) 8 ∧
      apart (physical (stack+0xc0)) 24 (physical addr) 8 ∧
      apart (physical (stack+0x138)) 8 (physical addr) 8 ∧
      apart (physical (stack+0x170)) 104 (physical addr) 8)) = true := by decide +kernel
  obtain ⟨first,second,third,last⟩ := of_decide_eq_true (List.all_eq_true.mp safe a ha)
  exact post.keep word first second third last

end M0.Runtime.FrameAllocator.Resume
