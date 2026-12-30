import M0.Runtime.Kspace.Pool.Success.Prepare
import M0.Runtime.Kspace.Pool.BalanceCall.Link

/-! The drop call leaves all thirteen saved words available for
restoration. The balancing call receives the saved list pointer and
guard while retaining the success flag and physical block address. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s u v w y t : State} {r : RegMap} {a : PAddr} {m : Model}
    {req k : Nat} {split : Bool}

theorem returnReady (h : Ready b m req k a s r u) (e : Effect s.mem w.mem)
    (sp : w.regs.get 2 = Miss.stack) : GlobalReturn.Ready w r := by
  obtain ⟨_,saved,ret⟩ := h.choice.saved
  refine ⟨?_,?_,ret⟩
  · rw [h.stack]; exact sp
  rw [h.stack] at saved ⊢
  exact e.saved saved

theorem postOf (p : Plan b) (h : Ready b m req k a s r u)
    (d : Prepared b m req k a s v split)
    (done : Finish.Post b v w req a Miss.stack (pending m req k a).amount)
    (ret : GlobalReturn.Post true w r y) (call : BalanceCall.Post y t) :
    Post b m req k a s r t := by
  have edit := d.effect.trans (finishEffect p d.args done)
  have stock := debit p d.args done (d.single (Stock.Stored.ofLists h.choice.stored)) d.tag
  have mem := call.mem.trans ret.mem
  have stack := (ret.regs 2 (by decide)).trans h.stack
  refine ⟨call.tag.trans ret.a0,call.addr.trans (ret.a1.trans done.address),
    (call.keeps 2 (by decide)).trans stack,
    (call.keeps 3 (by decide)).trans (ret.gp.trans (done.gp.trans d.gp)),
    call.lists.trans (ret.regs 18 (by decide)),call.guard.trans stack,call.ra,?_,?_,?_,?_,?_,
    bytes h.choice.small h.budget,?_,?_,?_,?_⟩
  · exact call.restored ret
  · rw [mem]; exact edit.toShape
  · rw [mem]; exact edit.keep
  · rw [mem]; exact stock
  · rw [mem,← amount m req k a]; exact stock.amount
  · rw [mem]; exact interior p d.args done d.interior
  · rw [mem]; exact done.unused
  · rw [mem]
    exact done.descriptor p d.args d.interior.frame d.tag (by decide) (.inr (by decide))
  intro y frame outside later j x word idx
  obtain ⟨xs,head,_⟩ := h.detached
  have diff : a ≠ y := fun eq => outside k h.small (by rw [head,eq]; exact List.mem_cons_self)
  rw [mem]
  exact done.unaffected p d.args frame diff (d.copy frame outside later word idx) idx

namespace Post
variable (post : Post b m req k a s r t)
include post

theorem absent (j : Nat) (small : j < 32) : a ∉ (result m req k a).heads j :=
  post.stored.absent post.unlinked j small

/-- No frame in the entire returned interval heads a remaining list,
including the pages strictly inside the selected left half. -/
theorem detached {x : PAddr} (frame : Slot.Frame b x) (lo : a.toNat ≤ x.toNat)
    (hi : x.toNat < a.toNat + Buddy.chunkBytes req) (j : Nat) (small : j < 32) :
    x ∉ (result m req k a).heads j := by
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · rw [← BitVec.eq_of_toNat_eq eq]; exact post.absent j small
  exact post.stored.free (post.interior.free frame lt hi) j small

theorem framed (old : Framed s.mem) : Framed t.mem := old.keep post.shape

theorem early {q n x} (old : Word s.mem q n x) (ok : Outside q n := by decide +kernel) :
    Word t.mem q n x := post.keep old ok

end Post
end M0.Runtime.Kspace.Pool.Success
