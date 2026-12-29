import M0.Code.Advance
import M0.Runtime.Allocation.CountMarker

/-! The short-name branch of count_processors when the search for an
at sign fails. The register holding the negative loop index reaches
the initial negative length exactly on the final byte. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Allocation.Processors.CpuMap
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report
open M0.Runtime.Allocation.Processors.Name

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def endPC := rv_pc% KA.processorCount [72]

/-- Every byte is readable and none is the unit-address delimiter. -/
def Plain (b : BootConfig) (m : Memory) (a : PAddr) (n : Nat) : Prop :=
  ∀ j < n, ∃ x : BitVec 8, Byte b m (a + BitVec.ofNat 64 j) x ∧ Load.lbu.extend x ≠ 64

variable {b : BootConfig} {r : RegMap} {m : Memory} {i n : Nat} {x : BitVec 8}

private theorem last (h : Byte b m (r.get 11) x) (marker : r.get 24 = 64)
    (ne : Load.lbu.extend x ≠ 64) (done : r.get 12 = r.get 10 + 0xffffffffffffffff) :
    program.run b.ram scanPC ⟨r,m⟩ 2 = some (endPC,⟨nextByte r x,m⟩) := by
  have eq : suffixRun processorCount_at67 1 b.ram ((rv_next% scanPC [1]),⟨atByte r x,m⟩) =
      (Act.run (rv_next% scanPC [1]) (rv_next% scanPC [2]) ⟨atByte r x,m⟩
        (.core (.simple (.branch .BEQ 13 24 0x2a))) b.ram).bind (suffixRun processorCount_at67 2 b.ram) := by
    kernel_rfl
  have test : MachCSL.bcond .BEQ ((atByte r x).get 13) ((atByte r x).get 24) = false := by
    change (Load.lbu.extend x == r.get 24) = false
    rw [marker]
    exact beq_eq_false_iff_ne.mpr ne
  rw [branch (pc := (rv_next% scanPC [1])) (k := 0x2a) test] at eq
  have mid : program.step b.ram scanPC ⟨r,m⟩ = some ((rv_next% scanPC [2]),⟨atByte r x,m⟩) :=
    (byte h).trans (eq.trans (by rfl))
  have tail : program.step b.ram (rv_next% scanPC [2]) ⟨atByte r x,m⟩ =
      (Act.run (rv_next% scanPC [4]) endPC ⟨((atByte r x).set 10
        (applyWord (· + ·) (r.get 10) 0xffffffffffffffff)).set 11
        (applyWord (· + ·) (r.get 11) 1),m⟩
        (.core (.simple (.branch .BNE 12 10 0x1ff4))) b.ram).bind (suffixRun processorCount_at69 3 b.ram) := by
    kernel_rfl
  have cmp : MachCSL.bcond .BNE ((nextByte r x).get 12) ((nextByte r x).get 10) = false := by
    change (r.get 12 != r.get 10 + 0xffffffffffffffff) = false
    rw [done]
    simp
  have finish := branch (pc := (rv_next% scanPC [4])) (npc := endPC) (bank := b.ram) (m := m) (k := 0x1ff4) cmp
  unfold nextByte at finish
  refine first mid ?_
  rw [Replay.Program.run,tail,applyWord_eq,applyWord_eq,finish]
  rfl

private theorem live (h : Live r i) (x : BitVec 8) : Live (nextByte r x) i :=
  ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩

private theorem step (u : PAddr) :
    u + 0xffffffffffffffff = u - 1 := by rw [BitVec.sub_eq_add_neg]; rfl

private theorem rest {a : PAddr} (h : Plain b m a (n+1)) : Plain b m (a+1) n := by
  intro j hj
  obtain ⟨v,hv,ne⟩ := h (1+j) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at hv
  exact ⟨v,hv,ne⟩

theorem scan (h : Live r i) (data : Plain b m (r.get 11) n)
    (lo : 0 < n) (hi : n ≤ 15)
    (diff : r.get 12 = r.get 10 - BitVec.ofNat 64 n) :
    ∃ q, program.run b.ram scanPC ⟨r,m⟩ (2*n) = some (endPC,⟨q,m⟩) ∧
      Live q i ∧ q.get 8 = r.get 8 ∧ q.get 27 = r.get 27 := by
  induction n generalizing r with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨v,hv,ne⟩ := data 0 lo
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at hv
    by_cases lastByte : n = 0
    · subst n
      exact ⟨_,last hv h.marker ne (by rw [step]; exact diff),live h v,rfl,rfl⟩
    have more : r.get 12 ≠ r.get 10 + 0xffffffffffffffff := by
      rw [step,diff,Ne,BitVec.sub_right_inj]
      intro eq
      have en := congrArg BitVec.toNat eq
      change (n+1) % (2^64) = 1 at en
      omega
    have again := Name.skip hv h.marker ne more
    have nextDiff : (nextByte r v).get 12 =
        (nextByte r v).get 10 - BitVec.ofNat 64 n := by
      change r.get 12 = r.get 10 + 0xffffffffffffffff - _
      rw [step,BitVec.sub_sub,diff,Nat.add_comm n 1,BitVec.ofNat_add]
      rfl
    obtain ⟨q,run,l,a,c⟩ := ih (live h v) (rest data) (by omega) (by omega) nextDiff
    rw [show 2*(n+1) = 2+2*n by omega]
    exact ⟨q,transfer again run,l,a,c⟩

def copyLen (r : RegMap) := r.set 11 (r.get 27)

private theorem noMatch (h : Live r i) (wrongLen : r.get 27 ≠ 3)
    (bank : RamBank) (m : Memory) :
    program.run bank endPC ⟨r,m⟩ 3 = some (nextPC,⟨copyLen r,m⟩) := by
  have jump : program.step bank endPC ⟨r,m⟩ =
      some ((rv_pc% KA.processorCount [91]),⟨r,m⟩) := by kernel_rfl
  have move : program.step bank (rv_pc% KA.processorCount [91]) ⟨r,m⟩ =
      some ((rv_pc% KA.processorCount [92]),⟨r.set 11 (applyWord (· + ·) 0#64 (r.get 27)),m⟩) := by
    kernel_rfl
  rw [applyWord_eq,BitVec.zero_add] at move
  let addr := rv_pc% KA.processorCount [92]
  have cmp : program.step bank addr ⟨copyLen r,m⟩ =
      (Act.run addr comparePC ⟨copyLen r,m⟩
        (.core (.simple (.branch .BNE 11 25 0x1f78))) bank).bind (suffixRun processorCount_at92 1 bank) := by
    unfold addr
    kernel_rfl
  have taken : bcond .BNE ((copyLen r).get 11) ((copyLen r).get 25) = true := by
    change (r.get 27 != r.get 25) = true
    rw [h.three]
    exact bne_iff_ne.mpr wrongLen
  have br : Act.run addr comparePC ⟨copyLen r,m⟩
      (.core (.simple (.branch .BNE 11 25 0x1f78))) bank =
      some (nextPC,⟨copyLen r,m⟩) := by
    simp only [Act.run,Action.compute,computeSimple]
    rw [ite_eq_left (by unfold addr; decide +kernel),withWord_eq,withWord_eq,taken]
    unfold addr
    kernel_rfl
  rw [br] at cmp
  exact first jump (first move (first (k := 0) (cmp.trans (by rfl)) rfl))

structure Tag (b : BootConfig) (m : Memory) (a : PAddr) (n : Nat) : Prop where
  length : Word m lengthPA 8 (BitVec.ofNat 64 n)
  lo : 0 < n
  hi : n ≤ 15
  mismatch : n ≠ 3
  plain : Plain b m a n

/-- The call to fdtChild receives the same stack and an unchanged
count. No property of the child subtree or of any string key is used. -/
structure Skipped (r q : RegMap) (i : Nat) : Prop where
  live : Live q i
  count : q.get 8 = r.get 8
  link : q.get 1 = backPC
  out : q.get 10 = sp+0xe0
  it : q.get 11 = Buffer.dst

theorem fromNode {a : PAddr} (p : Plan b allowHigh) (h : Live r i) (ptr : r.get 20 = a)
    (tag : Tag b m a n) :
    ∃ q, program.run b.ram nodePC ⟨r,m⟩ (2*n+8) = some (KA.fdtChild,⟨q,m⟩) ∧ Skipped r q i := by
  have size : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by have := tag.hi; omega)
  have before := Name.enter p h ptr tag.length (by rw [size]; exact tag.lo)
    (by rw [size]; exact tag.hi)
  let s := started r a (BitVec.ofNat 64 n)
  have keep : Live s i :=
    ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  obtain ⟨u,search,ready,same,len⟩ := scan keep tag.plain tag.lo tag.hi rfl
  have wrong : u.get 27 ≠ 3 := by
    rw [len]
    intro eq
    have e := congrArg BitVec.toNat eq
    exact tag.mismatch (size.symm.trans e)
  have jump := noMatch ready wrong b.ram m
  have hi : Live (copyLen u) i :=
    ⟨ready.stack,ready.gp,ready.count,ready.cpu,ready.type,ready.fromPtr,ready.toPtr,
      ready.threshold,ready.marker,ready.three⟩
  obtain ⟨call,done⟩ := childCall hi b.ram m
  rw [show 2*n+8 = 4 + (2*n + (3 + 1)) by omega]
  exact ⟨_,transfer before (transfer search (transfer jump (first (k := 0) call rfl))),
    done,same,rfl,rfl,rfl⟩

theorem skip {a : PAddr} (p : Plan b allowHigh) (h : Live r i) (node : Word m childPA 8 a)
    (nz : a ≠ 0) (tag : Tag b m a n) :
    ∃ q, program.run b.ram backPC ⟨r,m⟩ (2*n+9) = some (KA.fdtChild,⟨q,m⟩) ∧ Skipped r q i := by
  obtain ⟨head,live⟩ := nextChild p h node
  rw [loopDest,ite_eq_right (fun e => nz (beq_iff_eq.mp e))] at head
  obtain ⟨q,exec,post⟩ := fromNode p live rfl tag
  exact ⟨q,first head exec,post.live,post.count,post.link,post.out,post.it⟩

end M0.Runtime.Allocation.Processors.CpuMap
