import M0.Runtime.Stack.Rules
import M0.DeviceTree.Node.Scan
import M0.DeviceTree.Node.Child

/-! Byte and bounds facts for the next token. The binary contains a
separate branch for NOP which the current linked table does not cover. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def NoRootNop (dt : File) : Prop := Fdt.word dt (Fdt.word dt 8 + 8) ≠ 4

section
variable [win : Runtime.Stack.Window]

structure Tag (bank : RamBank) (st : Bytes) (m : Memory) (p : PAddr) (tok : Nat) : Prop where
  hi : Runtime.Stack.ByteAt bank st m (p + 0) 0
  b1 : Runtime.Stack.ByteAt bank st m (p + 1) 0
  b2 : Runtime.Stack.ByteAt bank st m (p + 2) 0
  lo : Runtime.Stack.ByteAt bank st m (p + 3) (BitVec.ofNat 8 tok)
end

theorem tagAt {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (st : Bytes) (m : Memory)
    {j : Nat} (room : j + 4 ≤ Fdt.word dt 36) (small : Fdt.word dt (Fdt.word dt 8 + j) < 256) :
    Tag i.config.ram st (blob pa dt :: m) (Find.ptr pa dt + BitVec.ofNat 64 j)
      (Fdt.word dt (Fdt.word dt 8 + j)) := by
  let off := Fdt.word dt 8 + j
  have h : Fdt.be dt off 4 < 256 := small
  simp only [Fdt.be] at h
  have byte (k : Nat) (hk : k < 4) :
      ByteAt i.config.ram st (blob pa dt :: m)
        (Find.ptr pa dt + BitVec.ofNat 64 j + BitVec.ofNat 64 k) (Dtb.byte dt (off + k)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show off + k = Fdt.word dt 8 + (j+k) by
      exact Nat.add_assoc _ _ _]
    exact atStructure i above mapped st m _ (by omega)
  have h0 := byte 0 (by decide)
  have h1 := byte 1 (by decide)
  have h2 := byte 2 (by decide)
  have h3 := byte 3 (by decide)
  unfold Dtb.byte at h0 h1 h2 h3
  rw [show dt.byte (off+0) = 0 by omega] at h0
  rw [show dt.byte (off+1) = 0 by omega] at h1
  rw [show dt.byte (off+2) = 0 by omega] at h2
  rw [show dt.byte (off+3) = Fdt.word dt off by simp only [Fdt.word, Fdt.be]; omega] at h3
  exact ⟨h0, h1, h2, h3⟩

theorem firstTag {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : NoRootNop dt) (st : Bytes) (m : Memory) :
    let t := Fdt.word dt (Fdt.word dt 8 + 8)
    Tag i.config.ram st (blob pa dt :: m) (Find.ptr pa dt + 8) t ∧
      (t = 1 ∨ t = 2 ∨ t = 3) := by
  have ok := firstChild i hn
  have tok := ok.token
  unfold NoRootNop at hp
  dsimp only at tok ⊢
  exact ⟨tagAt i above mapped st m (j := 8) ok.space (by omega), by omega⟩

def wordReady (r : RegMap) := r.set 10 4

theorem enough (c : Context) {r : RegMap} {st : Bytes} (m : Memory) {p n : PAddr}
    (cur : Cursor r p n) (size : 12 ≤ n.toNat) :
    program.run c.bank nextToken (frame r st m) 2 =
      some ((rv_pc% KA.nodeFind [280]), frame (wordReady r) st m) := by
  have j : program.run c.bank nextToken (frame r st m) 1 =
      some ((rv_pc% KA.nodeFind [279]), frame (wordReady r) st m) := by
    have cond : bcond .BLTU ((wordReady r).get 26) ((wordReady r).get 10) = false := by
      change bcond .BLTU (r.get 26) 4 = false
      rw [cur.remaining]
      simp only [bcond, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub]
      change ¬ (2^64 - 8 + n.toNat)%(2^64) < 4
      omega
    rw [one Blocks.nodeFind_at277]
    simp only [sites, Blocks.nodeFind_at277, basic, Option.getD_some]
    rw [core (rv_pc% KA.nodeFind [278]) 10 4]
    change Early.run _ (frame (wordReady r) st m) _ _ = _
    rw [branch .BLTU 26 10 (-0x66) false (rv_pc% KA.nodeFind [279]) cond]
    rfl
  refine Program.chain (n := 1) j ?_
  have cond : bcond .BLTU ((wordReady r).get 27) ((wordReady r).get 13) = false := by
    change bcond .BLTU (r.get 27) (r.get 13) = false
    rw [cur.limit, cur.word]
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr (afterToken (by omega))
  rw [one Blocks.nodeFind_at279]
  simp only [sites, Blocks.nodeFind_at279, basic, Option.getD_some]
  rw [branch .BLTU 27 13 6 false (rv_pc% KA.nodeFind [280]) cond]
  rfl

end M0.Runtime.Node
