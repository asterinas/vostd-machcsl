import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Allocation.LookupGate
import M0.Runtime.Allocation.Compare.Link

/-! Bytewise comparison of the linked property key with a nonempty
name in the FDT string table, for arbitrary equal key lengths. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

abbrev Equal := Compare.Equal

def compare (u : RegMap) :=
  let t := ((u.set 10 (u.get 19)).set 11 (u.get 18)).set 12 (u.get 9)
  (t.set 1 (PcRel.upper (rv_next% comparePC [3]) KA.memcmp)).set 1 matchPC

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {u : RegMap} {b : BootConfig} {k : Nat} {p : PAddr}

theorem invokeCompare (bank : RamBank) (m : Memory) (h : Regs r u off) :
    program.step bank comparePC ⟨u,m⟩ = some (KA.memcmp,⟨compare u,m⟩) ∧
      Regs r (compare u) off ∧ (compare u).get 19 = u.get 19 := by
  have eq : program.step bank comparePC ⟨u,m⟩ =
      some (KA.memcmp,⟨compare u,m⟩) := by
    have e : program.step bank comparePC ⟨u,m⟩ =
        some (KA.memcmp,⟨((((u.set 10 (applyWord (· + ·) 0#64 (u.get 19))).set 11
          (applyWord (· + ·) 0#64 (u.get 18))).set 12 (applyWord (· + ·) 0#64 (u.get 9))).set 1
          (PcRel.upper (rv_next% comparePC [3]) KA.memcmp)).set 1 matchPC,m⟩) := by kernel_rfl
    simp only [applyWord_eq,BitVec.zero_add] at e
    exact e
  exact ⟨eq,⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩,rfl⟩

theorem Regs.preserve {t : RegMap} (h : Regs r u off) (kept : Compare.Preserved u t) :
    Regs r t off :=
  ⟨(kept 2 (by decide)).trans h.sp,(kept 3 (by decide)).trans h.gp,
    (kept 4 (by decide)).trans h.tp,(kept 8 (by decide)).trans h.out,
    (kept 9 (by decide)).trans h.len,(kept 18 (by decide)).trans h.key,
    (kept 20 (by decide)).trans h.buf,(kept 21 (by decide)).trans h.four,
    (kept 22 (by decide)).trans h.nop,(kept 23 (by decide)).trans h.seven,
    (kept 24 (by decide)).trans h.prop,(kept 25 (by decide)).trans h.high.1,
    (kept 26 (by decide)).trans h.high.2.1,(kept 27 (by decide)).trans h.high.2.2⟩

def selected (z : PAddr) := if Compare.narrowed z = 0 then copyPC else skipPC

theorem selectName (bank : RamBank) (m : Memory) {z : PAddr} (ret : u.get 10 = z) :
    program.step bank matchPC ⟨u,m⟩ =
      some (selected z,⟨u.set 10 (Compare.narrowed z),m⟩) := by
  have eq : program.step bank matchPC ⟨u,m⟩ =
      (Act.run (rv_next% matchPC [1]) skipPC
        ⟨u.set 10 (Compare.narrowed (u.get 10 + 0#64)),m⟩
        (.core (.simple (.branch .BEQ 10 0 0x2a))) bank).bind (suffixRun Blocks.cpuProperty_at74 2 bank) := by
    kernel_rfl
  rw [eq,BitVec.add_zero,ret]
  let v := u.set 10 (Compare.narrowed z)
  unfold selected
  split
  · rename_i hit
    have taken : bcond .BEQ (v.get 10) (v.get 0) = true := beq_iff_eq.mpr hit
    rw [Allocation.branchTaken (pc := (rv_next% matchPC [1])) (k := 0x2a) (dest := copyPC) taken]
    rfl
  rename_i bad
  have fall : bcond .BEQ (v.get 10) (v.get 0) = false := beq_eq_false_iff_ne.mpr bad
  rw [Allocation.branch (pc := (rv_next% matchPC [1])) (k := 0x2a) fall]
  rfl

theorem compareName {steps : Nat} {z : PAddr} (h : Regs r u off)
    (len : r.get 13 = Ascii.idx k) (small : k < 2^64)
    (scan : Compare.Scan b m (u.get 19) (r.get 12) k steps z) :
    ∃ v, program.run b.ram comparePC ⟨u,m⟩ (steps+3) = some (selected z,⟨v,m⟩) ∧
      Regs r v off ∧ v.get 19 = u.get 19 := by
  obtain ⟨call,regs,_⟩ := invokeCompare b.ram m h
  have n : (compare u).get 12 = Ascii.idx k := h.len.trans len
  have bytes : Compare.Scan b m ((compare u).get 10) ((compare u).get 11) k steps z := by
    change Compare.Scan b m (u.get 19) (u.get 18) k steps z
    rwa [h.key]
  obtain ⟨v,run,post,ret⟩ := bytes.returnTo (ret := matchPC) n small rfl
  have check := selectName b.ram m ret
  have stable := post.set 10 (Compare.narrowed z)
  exact ⟨_,first call (transfer run (first (k := 0) check rfl)),regs.preserve stable,
    stable 19 (by decide)⟩

theorem matchName (h : Regs r u off) (len : r.get 13 = Ascii.idx k) (small : k < 2^64)
    (bytes : Equal b m (u.get 19) (r.get 12) k) :
    ∃ v, program.run b.ram comparePC ⟨u,m⟩ (2*k+1+3) = some (copyPC,⟨v,m⟩) ∧
      Regs r v off ∧ v.get 19 = u.get 19 :=
  compareName h len small (Compare.Equal.scan bytes)

end M0.Runtime.Allocation.Processors.Lookup
