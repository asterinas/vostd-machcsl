import M0.Runtime.FrameAllocator.Advance.Spec
import M0.Runtime.FrameAllocator.Sweep.Link
import M0.Runtime.FrameAllocator.Resume.Link
import M0.Runtime.FrameAllocator.Return.Link

/-! Resume in the same row when it contains another interval.
Otherwise scan later rows, including those entirely consumed during
boot. With no row left, restore the frame before returning. -/
namespace M0.Runtime.FrameAllocator.Advance
open MachCSL M0.Early Metadata Metadata.Borrow Allocation Pools M0.Regions.Normalize
open Scan (Interval)
open Schedule (Job pair following)

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

variable {rs : List Region} {r : RegMap} {a : Arena} {low high : PAddr}
    {x : Job} {xs : List Job} {s : State}

private theorem forward (h : Ready rs a low high x r s) (lt : x.index < rs.length) :
    let lo := lower a low
    let hi := upper a high
    let pick := following lo hi rs x
    ∃ t, Route body entry s (Sweep.dest pick) t ∧ Sweep.Post rs.length lo hi pick s t := by
  obtain ⟨t,path,out⟩ := Resume.run h.resume
  have first : Route body entry s (Iterator.dest
      (Iterator.successor (pair (lower a low) x.region) (upper a high) x.item)) t := by
    apply path.grow
    intro site hit
    simp only [Resume.sites,body,Sweep.sites,Submit.sites,List.mem_append] at hit ⊢
    grind only
  dsimp only [following]
  cases pick : Iterator.successor (pair (lower a low) x.region) (upper a high) x.item with
  | some k =>
    rw [pick] at first out
    exact ⟨t,first,Sweep.Post.chosen out⟩
  | none =>
    rw [pick] at first out
    obtain ⟨u,rest,post⟩ := Sweep.afterRow (out.edit.inputs h.input) out.row lt
    exact ⟨u,first.thenRun (rest.right Resume.added),post.prepend out.edit out.gp⟩

theorem run (h : Ready rs a low high x r s)
    (suffix : (x::xs) <:+ Schedule.all (lower a low) (upper a high) rs) :
    ∃ t, Route sites entry s (dest xs.head?) t ∧
      Post rs.length (lower a low) (upper a high) xs.head? r s t := by
  obtain ⟨_,lt,_⟩ := Schedule.locate suffix
  obtain ⟨v,path,out⟩ := forward h lt
  rw [Schedule.following_eq suffix] at path out
  cases pick : xs.head? with
  | some y =>
    rw [pick] at path out
    exact ⟨v,path.left Return.sites,out.gp,out.edit,out.args,fun bad => nomatch bad⟩
  | none =>
    rw [pick] at path out
    have saved := h.saved.keep out.edit.broad
    obtain ⟨t,last,post⟩ := Return.run (s := v) (Return.ready saved out.regs.sp h.stack)
    exact ⟨t,path.append (Route.exactRun last),post.gp.trans out.gp,
      out.edit.trans (Iterator.noChange post.mem),(fun _ bad => nomatch bad),fun _ => post.regs⟩

end M0.Runtime.FrameAllocator.Advance
