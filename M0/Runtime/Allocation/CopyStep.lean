import M0.Code.Advance
import M0.Runtime.Allocation.Frame

/-! One iteration of the linked memcpy doubleword loop. The destination
is reached through the linear mapping while the source uses the kernel
mapping. Both accesses are checked against the input RAM bank. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def copyPC := rv_pc% KA.memcpyImpl [46]
def copyExit := rv_pc% KA.memcpyImpl [51]
def copyLink := rv_pc% KA.copyBsp [72]

def endPtr (d : PAddr) := direct d + 4096

structure CopyRegs (d : PAddr) (i : Nat) (r : RegMap) : Prop where
  link : r.get 1 = copyLink
  sp : r.get 2 = callerSP - 16
  src : r.get 11 = KA.cpuLocal
  size : r.get 12 = 4096
  last : r.get 13 = endPtr d
  dst : r.get 14 = wordAt (direct d) i
  bytes : r.get 15 = 4096
  ptr : r.get 16 = wordAt KA.cpuLocal i

/-- Register facts that a memcpy call must preserve for the outer loop. -/
def Keeps (r t : RegMap) := ∀ i : Reg,
  i.toNat = 3 ∨ i.toNat = 8 ∨ i.toNat = 9 ∨ 18 ≤ i.toNat → t.get i = r.get i

theorem Keeps.refl (r : RegMap) : Keeps r r := fun _ _ => rfl
theorem Keeps.trans {r s t : RegMap} (h : Keeps r s) (g : Keeps s t) : Keeps r t :=
  fun i hi => (g i hi).trans (h i hi)

theorem Keeps.write (r : RegMap) (k : Reg) (v : PAddr)
    (hk : k.toNat < 3 ∨ k.toNat = 6 ∨ 10 ≤ k.toNat ∧ k.toNat < 18 := by decide +kernel) :
    Keeps r (r.set k v) := by
  intro i hi
  have ne : i ≠ k := by intro e; subst i; omega
  simp only [RegMap.get, RegMap.set, ite_eq_right ne]

variable {d : PAddr} {i : Nat} {b : BootConfig} {r : RegMap} {m : Memory} {v : PAddr}

theorem Page.beforeEnd (q : Page b d) (hi : i ≤ 512) :
    (wordAt (direct d) i).ult (endPtr d) = decide (i < 512) := by
  have a := q.linearWord hi
  have last := q.linearWord (i := 512) (Nat.le_refl _)
  have h : endPtr d = wordAt (direct d) 512 := rfl
  unfold BitVec.ult
  rw [h, a, last]
  exact decide_eq_decide.mpr (by omega)

def moved (r : RegMap) (v : PAddr) :=
  ((r.set 17 v).set 14 (r.get 14 + 8)).set 16 (r.get 16 + 8)

theorem CopyRegs.moved (h : CopyRegs d i r) (v : PAddr) :
    CopyRegs d (i+1) (moved r v) := by
  refine ⟨h.link, h.sp, h.src, h.size, h.last, ?_, h.bytes, ?_⟩
  · change r.get 14 + 8 = _
    rw [h.dst, wordAt_succ]
  · change r.get 16 + 8 = _
    rw [h.ptr, wordAt_succ]

theorem movedKeeps (r : RegMap) (v : PAddr) : Keeps r (moved r v) :=
  ((Keeps.write r 17 v).trans (Keeps.write _ 14 _)).trans (Keeps.write _ 16 _)

private theorem loopBranch (r : RegMap) (m : Memory) (bank : RamBank) :
    Act.run (rv_pc% KA.memcpyImpl [50]) copyExit ⟨r,m⟩
        (.core (.simple (.branch .BLTU 14 13 0x1ff4))) bank =
      some ((if (r.get 14).ult (r.get 13) then copyPC else copyExit), ⟨r,m⟩) := by
  simp only [Act.run, Action.compute, computeSimple]
  rw [ite_eq_left (by decide +kernel), withWord_eq, withWord_eq]
  rfl

theorem copyStep {allowHigh : Bool} (p : Plan b allowHigh) (q : Page b d) (hi : i < 512) (h : CopyRegs d i r)
    (src : Word m (wordAt sourcePA i) 8 v) (out : Has m (wordAt d i) 8) :
    program.step b.ram copyPC ⟨r,m⟩ =
      some ((if i+1 < 512 then copyPC else copyExit), ⟨moved r v, put (wordAt d i) 8 v m⟩) := by
  have eq : program.step b.ram copyPC ⟨r,m⟩ =
      (Act.run copyPC (rv_next% copyPC [1]) ⟨r,m⟩ (.load .ld 17 16 0) b.ram).bind
        (suffixRun memcpyImpl_at46 1 b.ram) := by kernel_rfl
  have dest : suffixRun memcpyImpl_at46 1 b.ram ((rv_next% copyPC [1]), ⟨r.set 17 v,m⟩) =
      (Act.run (rv_next% copyPC [1]) (rv_next% copyPC [2]) ⟨r.set 17 v,m⟩ (.store .sd 14 17 0) b.ram).bind
        (suffixRun memcpyImpl_at46 2 b.ram) := by kernel_rfl
  have tail (t : Memory) : suffixRun memcpyImpl_at46 2 b.ram ((rv_next% copyPC [2]), ⟨r.set 17 v,t⟩) =
      (Act.run (rv_pc% KA.memcpyImpl [50]) copyExit
        ⟨((r.set 17 v).set 14 (applyWord (· + ·) (r.get 14) 8)).set 16
          (applyWord (· + ·) (r.get 16) 8),t⟩
        (.core (.simple (.branch .BLTU 14 13 0x1ff4))) b.ram).bind (suffixRun memcpyImpl_at46 5 b.ram) := by
    kernel_rfl
  have sa : r.get 16 + BitVec.signExtend 64 (0#12) = wordAt KA.cpuLocal i := by
    rw [show BitVec.signExtend 64 (0#12) = 0#64 by decide, BitVec.add_zero, h.ptr]
  have da : (r.set 17 v).get 14 + BitVec.signExtend 64 (0#12) = wordAt (direct d) i := by
    change r.get 14 + 0#64 = _
    rw [BitVec.add_zero, h.dst]
  obtain ⟨ps,ls⟩ := p.srcLegal hi
  obtain ⟨pd,ld⟩ := q.dstLegal p hi
  rw [eq, load (op := .ld) (d := 17) (rs := 16) (k := 0) sa ps ls src (by decide), Option.bind_some]
  change suffixRun memcpyImpl_at46 1 b.ram ((rv_next% copyPC [1]), ⟨r.set 17 v,m⟩) = _
  rw [dest, store (op := .sd) (rs := 14) (rt := 17) (k := 0) da pd ld out, Option.bind_some]
  change suffixRun memcpyImpl_at46 2 b.ram ((rv_next% copyPC [2]), ⟨r.set 17 v,put (wordAt d i) 8 v m⟩) = _
  rw [tail, applyWord_eq, applyWord_eq, loopBranch, Option.bind_some]
  have hm := h.moved v
  have hb : ((moved r v).get 14).ult ((moved r v).get 13) = decide (i+1 < 512) := by
    rw [hm.dst, hm.last, q.beforeEnd hi]
  unfold moved at hb
  simp only [hb, decide_eq_true_eq]
  rfl

end M0.Runtime.Allocation
