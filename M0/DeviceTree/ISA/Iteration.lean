import M0.DeviceTree.ISA.Merge

/-! One enabled CPU, from the property lookup result to the next node.
The counter and both previous masks are arbitrary machine words. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

namespace Isa

def blocks := 1 + count + 2

structure Selected (r : RegMap) (st : Bytes) (p : PAddr) : Prop extends Args r st p where
  found : slot st 0x118 ≠ 0
  more : slot st 0xd0 ≠ 0
  active : read st (off+0x110) 1 = 0

structure Updated (r t : RegMap) (st u : Bytes) : Prop where
  sp : t.get 2 = KernelInit.frameSP
  gp : t.get 3 = r.get 3
  tp : t.get 4 = r.get 4
  fp : t.get 8 = r.get 8
  one : t.get 9 = 1
  four : t.get 27 = 4
  low : slot u 0x68 = KernelInit.Isa.low &&& slot st 0x68
  high : slot u 0x70 = KernelInit.Isa.high &&& slot st 0x70
  seen : slot u 0x78 = slot st 0x78 + 1
  copyLow : slot u 0x80 = slot u 0x68
  copyHigh : slot u 0x88 = slot u 0x70
  outside : ∀ j, writable j = false → (j < off+0x68 ∨ off+0x90 ≤ j) → u j = st j

variable {r t : RegMap} {st u : Bytes}

theorem permit_gap {b j : Nat} (lo : b+0x50 ≤ j) (hi : j < b+0x1d8) :
    permit b j = false := by
  simp [permit]
  omega

theorem noScratch {b j : Nat} (h : permit b j = false) :
    ¬ (b+0x1d8 ≤ j ∧ j < b+0x21a) := by
  intro hj
  simp [permit,hj.1,hj.2] at h

theorem Done.stable (h : Done r t st u) {pos n : Nat}
    (lo : 0x50 ≤ pos) (hi : pos+n ≤ 0x1d8) :
    read u (off+pos) n = read st (off+pos) n := by
  apply bv_eq_of_bytes
  intro i hi'
  rw [nth_read _ _ _ _ hi',nth_read _ _ _ _ hi']
  apply h.outside
  exact permit_gap (by omega) (by omega)

theorem updated (h : Done r t st u) :
    Updated r (incremented (masks t u) (folded u t)) st (inc (folded u t)) := by
  have l : low u = KernelInit.Isa.low &&& slot st 0x68 := by
    simp only [low,slot,h.low,h.stable (pos := 0x68) (n := 8) (by decide) (by decide)]
  have v : high u = KernelInit.Isa.high &&& slot st 0x70 := by
    simp only [high,slot,h.high,h.stable (pos := 0x70) (n := 8) (by decide) (by decide)]
  have a : slot (inc (folded u t)) 0x68 = low u := by
    change read (write (write (write u (off+0x1d8) 8 (t.get 21)) (off+0x1f8) 8
      (t.get 18)) (off+0x68) 8 (low u)) (off+0x68) 8 = _
    exact Node.read_write ..
  have b : slot (inc (folded u t)) 0x70 = high u := by
    simp only [slot,inc,folded]
    rw [Node.read_other _ _ _ _ (by decide),Node.read_other _ _ _ _ (by decide),Node.read_write]
  refine ⟨h.sp,h.gp,h.tp,h.fp,h.one,h.four,a.trans l,b.trans v,?_,?_,?_,?_⟩
  · rw [slot,inc,Node.read_write]
    have eq : slot (folded u t) 0x78 = slot u 0x78 := by kernel_rfl
    rw [eq,slot,h.stable (by decide) (by decide)]
    rfl
  · rw [a,slot,inc,folded,Node.read_other _ _ _ _ (by decide),
      Node.read_other _ _ _ _ (by decide),Node.read_other _ _ _ _ (by decide),Node.read_write]
  · rw [b,slot,inc,folded,Node.read_other _ _ _ _ (by decide),Node.read_write]
  intro j outside away
  have no := noScratch (b := off) (j := j) outside
  rw [inc,folded]
  repeat rw [write,ite_eq_right (by omega)]
  exact h.outside j outside

theorem finish (c : Node.Context) (h : Done r t st u) {m : Memory}
    (more : slot st 0xd0 ≠ 0) (active : read st (off+0x110) 1 = 0) :
    ∃ q v, program.run c.bank exitPC (Stack.frame t u m) 2 =
        some (nextPC,Stack.frame q v m) ∧ Updated r q st v := by
  have more' : slot u 0xd0 ≠ 0 := by
    rw [slot,h.stable (by decide) (by decide)]
    exact more
  have active' : read (folded u t) (off+0x110) 1 = 0 := by
    change read u (off+0x110) 1 = 0
    rw [h.stable (by decide) (by decide),active]
  exact ⟨_,_,Replay.Program.chain (merge c h.sp more') (increment c h.sp active'),updated h⟩

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  (i : Input machine dt pa fw) {j : Nat} {ro : Bytes}

theorem iteration (mapped : pa.toNat + dt.size ≤ 2^39)
    (inside : Stack.localBank.Within i.config.ram) (above : Stack.localBank.limit < pa.toNat)
    (aligned : j % 8 = 0) (slice : Slice dt j size text) (image : roOK ro = true)
    (a : Selected r st (location pa j)) (m : Memory) :
    let mem := Node.blob pa dt :: ⟨initRoPA,initRoSize,ro⟩ :: m
    ∃ t u, program.run i.config.ram headPC (Stack.frame r st mem) blocks =
      some (nextPC,Stack.frame t u mem) ∧ Updated r t st u := by
  let c : Node.Context := ⟨i.config.ram,Node.blob pa dt,m,inside,Nat.le_of_lt above⟩
  have pre : Args (r.set 10 (slot st 0x118)) st (location pa j) :=
    ⟨a.sp,a.one,a.ptr,a.length,a.names,a.four,a.rv32,a.sep,a.limit⟩
  obtain ⟨t,u,h,done⟩ := fromFile i mapped inside above aligned slice image pre m
  have actual : Done r t st u := ⟨done.sp,done.gp,done.tp,done.fp,done.one,done.length,
    done.last,done.four,done.low,done.high,done.outside⟩
  have start := Replay.Program.chain (found c a.sp a.found) h
  obtain ⟨q,v,exec,result⟩ := finish c actual (m := Node.blob pa dt :: ⟨initRoPA,initRoSize,ro⟩ :: m)
    a.more a.active
  exact ⟨q,v,Replay.Program.chain start exec,result⟩

end Isa

end M0.Runtime.Reloc
