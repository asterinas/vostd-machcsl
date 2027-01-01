import M0.Certificates.Family.Queries.FindNext.Route

/-! Narrow a comparison to a caller whose writable scratch range ends
below the argument frame. The cursor, child stack and result area are
independently bounded. No new comparison instructions are evaluated. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL M0.Early
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

local instance scopeWindow : Stack.Window := .whole

variable {a : SiteInfo} {high : Nat} {reserve : Bool} {img : Image} {dt : File} {mask : Mask} {j limit : Nat}

def Scope [w : Stack.Window] (a : SiteInfo) (high : Nat) (reserve : Bool := false) : Prop :=
  high ≤ 0xce70 ∧ a.point+16 ≤ high ∧ high ≤ w.size ∧
    (high = 0xce70 ∨
      offset ((a.stack+80)+336) ≤ high ∧ offset (a.cursor+8)+8 ≤ high ∧
      (if reserve && decide (0x9e40 ≤ w.size) then offset (a.out+0)+56 ≤ high ∨
        (0x9d20 ≤ offset (a.out+0) ∧ offset (a.out+0)+56 ≤ 0x9e40)
       else offset (a.out+0)+56 ≤ high))

theorem Fits.scope (fit : Fits a img dt limit) : Scope a 0xce70 :=
  ⟨Nat.le_refl _,fit.fits,by decide +kernel,Or.inl rfl⟩

variable [win : Stack.Window]

private theorem Scope.allowed (bound : Scope a high reserve) {i : Nat}
    (inside : permit a.stack a.cursor a.out i = true) (low : lowerStack i = true) :
    writes high reserve i = true := by
  rcases bound.2.2.2 with rfl | room
  · exact writes.below (of_decide_eq_true low)
  simp only [permit,Bool.or_eq_true,decide_eq_true_eq] at inside
  by_cases slots : reserve && decide (0x9e40 ≤ win.size) <;> simp [writes,slots] at room inside ⊢ <;> omega

private theorem Scope.same (bound : Scope a high reserve) :
    guarded (comparison img dt reserve) a.stack a.cursor a.out =
      guarded (limited img dt high reserve) a.stack a.cursor a.out := by
  have eq : (fun i => lowerStack i && permit a.stack a.cursor a.out i) =
      (fun i => writes high reserve i && permit a.stack a.cursor a.out i) := by
    funext i
    by_cases ok : permit a.stack a.cursor a.out i = true
    · simp only [ok,Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      refine ⟨bound.allowed ok,?_⟩
      intro wrote
      have := bound.1
      by_cases slots : reserve && decide (0x9e40 ≤ win.size) <;> simp [writes,slots,lowerStack] at wrote ⊢ <;> omega
    have no : permit a.stack a.cursor a.out i = false := by
      cases e : permit a.stack a.cursor a.out i
      · rfl
      exact False.elim (ok e)
    rw [no,Bool.and_false,Bool.and_false]
  unfold guarded comparison limited
  simp only [comparison,searchData,eq]

theorem Scope.reject (bound : Scope a high reserve)
    (rejected : ∀ r, Rejected mask (comparison img dt r) a.stack a.cursor a.out a.key j limit) :
    Rejected mask (limited img dt high reserve) a.stack a.cursor a.out a.key j limit := by
  obtain ⟨n,s,path,call,saved⟩ := rejected reserve
  rw [bound.same] at path
  have write : SkipTail.Writable (limited img dt high reserve) (a.out+0) 8 := by
    refine ⟨call.pending.writable.1,call.pending.writable.2.1,List.all_eq_true.mpr ?_⟩
    intro i mem
    refine bound.allowed ?_ (List.all_eq_true.mp call.pending.writable.2.2 i mem)
    have := List.mem_range.mp mem
    simp only [permit,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inr ⟨by omega,by omega⟩
  let c := call.pending
  exact ⟨n,s,path,⟨call.entry,call.device,
    ⟨c.miss,c.result,write,c.separate,c.live,c.link,c.base,c.cursor,c.count,c.child⟩,c.toSearching⟩,saved⟩

end M0.Runtime.Reloc.Family.Queries.FindNext
