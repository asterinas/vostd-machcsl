import M0.Runtime.Geometry.Search.Scan

/-! Common arithmetic and control transfers for the initial linear
searches. On the final miss the remaining-byte register wraps to -24,
but the loop exits before another array load. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Search

def left (k i : Nat) := word ((k-1)*24) - word (i * 24)

theorem left_zero (k : Nat) : left k 0 = word ((k-1)*24) := BitVec.sub_zero _

theorem left_succ (k i : Nat) : plus (left k i) 0xffffffffffffffe8 = left k (i+1) := by
  rw [plus_eq,left,left,Nat.add_mul,Nat.one_mul,word,word,word,BitVec.ofNat_add]
  rw [← BitVec.sub_sub,BitVec.sub_eq_add_neg (_ - _) (BitVec.ofNat 64 24)]
  rfl

theorem left_eq (i k : Nat) (h : i < k) (cap : k ≤ 512) :
    left k i = word ((k - i - 1)*24) := by
  rw [left,word,word,word,show (k - i - 1)*24 = (k-1)*24 - i*24 by omega]
  exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)

theorem limit_at (i k : Nat) (h : i < k) (cap : k ≤ 512) (d : Addr) :
    let rest := remaining (left k i)
    plus (plus (plus (widen (word i)) destination) rest) (24+d) = ptr k + d := by
  dsimp only
  rw [left_eq i k h cap]
  have e := limit_eq i (k - i - 1) (by omega) d
  rw [show i + 1 + (k - i - 1) = k by omega] at e
  exact e

theorem branch {i : Site} {ops : List Site} {pc : Addr} {r : RegMap} {m : Memory}
    (op : bop) (rs rt : Reg) (imm : BitVec 13) (dest fall : Addr) (take : Bool)
    (cond : bcond op (r.get rs) (r.get rt) = take)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .core (.simple (.branch op rs rt imm)) := by kernel_rfl)
    (hd : rs ≠ 0 := by decide)
    (hal : (pc + BitVec.signExtend 64 imm).toNat % 2 = 0 := by decide +kernel)
    (ht : pc + BitVec.signExtend 64 imm = dest := by kernel_rfl)
    (hn : i.row.npc i.pc = fall := by kernel_rfl) :
    Early.run pc ⟨r,m⟩ (i::ops) =
      Early.run (if take then dest else fall) ⟨r,m⟩ ops := by
  subst pc dest
  simp only [Early.run,ite_true,ha,Act.run,Action.compute,computeSimple,
    ite_eq_left (And.intro hd hal),withWord_eq,cond,hn,Option.map_some,Option.bind_some]

theorem ptr_add (i : Nat) (d : Addr) :
    plus (ptr i + d) 24 = ptr (i+1) + d := by rw [plus_eq,ptrOff_succ]

def tagged (q : Context) (tag : BitVec 8) (s : Early.State) :=
  q.frame s ∧ s.regs.get 7 = wide tag

def mulHi (x y : Addr) :=
  LeanRV64D.Functions.mult_to_bits_half .Unsigned .Unsigned x y .High

def scaledHi (z : Addr) :=
  plus (applyWord (· &&& ·) z 0xfffffffffffffff0) (withWord (withWord z (· >>> 4)) (· <<< 3))

end Search
end M0.Runtime.Geometry.Normalize
