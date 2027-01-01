import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Link

/-! Each successful iteration passes the next physical address in s9,
the matching direct-map address in s4 and a strictly smaller byte count
in s3. The invariant includes the final iteration with zero bytes left. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
open MachCSL M0.Early Allocation

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t : State} {d : Nat} {pa remaining limit : PAddr} {l : Page}

theorem Post.linear (post : Post s t d pa (direct pa) remaining l)
    (range : Cursor.Range limit) (account : pa.toNat + remaining.toNat = limit.toNat)
    (fits : l.width ≤ remaining.toNat) :
    t.regs.get 20 = direct (t.regs.get 25) ∧
    (t.regs.get 25).toNat + (t.regs.get 19).toNat = limit.toNat ∧
    (t.regs.get 19).toNat < remaining.toNat ∧
    (t.regs.get 25).toNat = pa.toNat + l.width ∧
    (t.regs.get 19).toNat + l.width = remaining.toNat := by
  have high := range.high
  have physical : pa.toNat + l.width < 2^64 := by omega
  have virtual : (direct pa).toNat + l.width < 2^64 := by
    change (0xffff800000000000 + pa.toNat) % 2^64 + l.width < 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have pos : 0 < l.width := by
    cases l with
    | base => decide +kernel
    | large k => cases k <;> decide +kernel
  obtain ⟨left,_,step⟩ := post.exactSize fits physical virtual
  refine ⟨?_,by omega,by omega,step,left⟩
  erw [post.target,post.following,direct_add]

theorem Post.aligned (post : Post s t d pa (direct pa) remaining l)
    (range : Cursor.Range limit) (account : pa.toNat + remaining.toNat = limit.toNat)
    (fits : l.width ≤ remaining.toNat) (h : pa.toNat % 4096 = 0) :
    (t.regs.get 25).toNat % 4096 = 0 ∧ (t.regs.get 19).toNat % 4096 = 0 := by
  have endAligned := range.aligned
  have step : l.width % 4096 = 0 := by
    cases l with
    | base => decide +kernel
    | large k => cases k <;> decide +kernel
  obtain ⟨_,balance,_,offset,_⟩ := post.linear range account fits
  constructor <;> omega

end M0.Runtime.Kspace.Table.DirectMap.Invoke.Next
