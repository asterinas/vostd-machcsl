import M0.Code.Advance
import M0.Runtime.Allocation.LookupStack

/-! Enter the processor property's linked search loop. All live
registers and the stack slots needed on return are explicit. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

structure StackData (r : RegMap) (st t : Bytes) (off : Nat) : Prop extends Slots r t off where
  owner : read t (off+32) 8 = KA.deviceTree
  flag : t (off+72) = 0
  stable : ∀ k, off+192 ≤ k → t k = st k

structure Regs (r t : RegMap) (off : Nat) : Prop where
  sp : t.get 2 = addr off
  gp : t.get 3 = r.get 3
  tp : t.get 4 = r.get 4
  out : t.get 8 = r.get 10
  len : t.get 9 = r.get 13
  key : t.get 18 = r.get 12
  buf : t.get 20 = addr (off+96)
  four : t.get 21 = 4
  nop : t.get 22 = 0x04000000
  seven : t.get 23 = 7
  prop : t.get 24 = 0x03000000
  high : t.get 25 = r.get 25 ∧ t.get 26 = r.get 26 ∧ t.get 27 = r.get 27

def prepared (r : RegMap) (off : Nat) :=
  let t := ((r.set 20 (addr (off+96))).set 21 4).set 22 0x04000000
  (t.set 23 7).set 24 0x03000000

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

theorem Slots.keep {t : Bytes} (h : Slots r st off)
    (keep : ∀ k, off+112 ≤ k → k < off+192 → t k = st k) : Slots r t off := by
  have eq (i : Nat) (hi : 112 ≤ i ∧ i+8 ≤ 192) : read t (off + i) 8 = read st (off + i) 8 :=
    Allocation.read_ext _ _ _ _ fun j _ => keep _ (by omega) (by omega)
  exact ⟨(eq 184 (by decide)).trans h.r1,
    (eq 176 (by decide)).trans h.r8,
    (eq 168 (by decide)).trans h.r9,
    (eq 160 (by decide)).trans h.r18,
    (eq 152 (by decide)).trans h.r19,
    (eq 144 (by decide)).trans h.r20,
    (eq 136 (by decide)).trans h.r21,
    (eq 128 (by decide)).trans h.r22,
    (eq 120 (by decide)).trans h.r23,
    (eq 112 (by decide)).trans h.r24⟩

theorem prepare {bank : RamBank} (st : Bytes) (m : Memory) (sp : r.get 2 = addr off) :
    program.run bank entryPC (frame r st m) 1 = some (loopPC,frame (prepared r off) st m) := by
  have eq : applyWord (· + ·) (r.get 2) 96 = addr (off+96) := by
    rw [applyWord_eq,sp]
    exact Runtime.Stack.plus _ _
  rw [one Blocks.cpuProperty_at32]
  simp only [sites,Blocks.cpuProperty_at32,basic,Option.getD_some]
  rw [Runtime.Stack.core (rv_next% entryPC [1]) 20 (applyWord (· + ·) (r.get 2) 96),eq]
  rfl

theorem start {desc : Nat} (whereAt : Placement desc) (c : Runtime.Stack.Context) (layout : Layout off out) (m : Memory)
    (sp : r.get 2 = addr (off+192)) (arg : r.get 11 = addr desc)
    (owner : read st (desc+72) 8 = KA.deviceTree)
    (slice : Slice st (desc+80) pa dt j) (nz : Node.Property.available dt j ≠ 0) :
    ∃ t u, program.run c.bank KA.cpuProperty (frame r st m) 2 = some (loopPC,frame t u m) ∧
      Regs r t off ∧ StackData r st u off ∧ Slice u off pa dt j ∧ t.get 10 = Node.Property.available dt j := by
  let s := spill r st off
  let q := args (pushed r off)
  let t := readNode q s desc
  have eq (k : Nat) (lo : 0x3d20 ≤ k) : read s k 8 = read st k 8 :=
    Allocation.read_ext _ _ _ _ fun j _ => spillKeep _ _ (by have := layout.before; omega)
  have ptr : t.get 12 = Node.Property.address pa dt j := (eq (desc+80) (by have := whereAt.above; omega)).trans slice.ptr
  have len : t.get 10 = Node.Property.available dt j := (eq (desc+88) (by have := whereAt.above; omega)).trans slice.len
  have tree : t.get 15 = KA.deviceTree := (eq (desc+72) (by have := whereAt.above; omega)).trans owner
  have base : t.get 2 = addr off := rfl
  have head : program.run c.bank KA.cpuProperty (frame r st m) 1 =
      some (entryPC,frame t (pack t s off) m) := by
    rw [push c layout m st sp,remember,readDescriptor whereAt c s m (show q.get 11 = addr desc from arg)]
    exact saveNode c layout s m base (by rw [len]; exact nz)
  have tail := prepare (bank := c.bank) (pack t s off) m base
  obtain ⟨a,b,d,flag⟩ := initialized len ptr tree s off
  refine ⟨_,_,Program.chain head tail,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨(slots r st off).keep ?_,d,flag,?_⟩,⟨a,b⟩,len⟩
  · intro k hk _
    exact initializedKeep _ _ (by omega)
  intro k hk
  exact (initializedKeep t s (by omega)).trans (spillKeep r st hk)

end M0.Runtime.Allocation.Processors.Lookup
