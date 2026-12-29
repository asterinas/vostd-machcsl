import M0.Code.Advance
import M0.Runtime.Allocation.UsableCall

/-! Both outcomes of the four-byte CPU status check, including signed
extension of its last byte and the immediate in the linked image. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def comparePC := rv_pc% KA.usableHarts [33]
def statusDone := rv_pc% KA.usableHarts [16]

def rejectPC := rv_pc% KA.usableHarts [46]

def pair (x y : BitVec 8) : PAddr :=
  (BitVec.setWidth 64 y <<< 8) ||| BitVec.setWidth 64 x

def quartet (x y u v : BitVec 8) : PAddr :=
  ((BitVec.signExtend 64 v <<< 24) ||| (BitVec.setWidth 64 u <<< 16)) ||| pair x y

inductive Four (bank : RamBank) (m : Memory) (a : PAddr) : Bool → Prop where
  | bytes {x y u v : BitVec 8}
      (first : ∀ st, ByteAt bank st m a x) (second : ∀ st, ByteAt bank st m (a+1) y)
      (third : ∀ st, ByteAt bank st m (a+2) u) (fourth : ∀ st, ByteAt bank st m (a+3) v) :
      Four bank m a (quartet x y u v == 0x79616b6f)

def complete (r : RegMap) (x y a d : BitVec 8) :=
  let u := ((r.set 11 (BitVec.setWidth 64 y)).set 12 (BitVec.setWidth 64 x)).set 13 (BitVec.setWidth 64 a)
  let v := ((u.set 10 (BitVec.signExtend 64 d)).set 11 (BitVec.setWidth 64 y <<< 8)).set 11 (pair x y)
  let q := (v.set 13 (BitVec.setWidth 64 a <<< 16)).set 10 (BitVec.signExtend 64 d <<< 24)
  let s := q.set 10 ((BitVec.signExtend 64 d <<< 24) ||| (BitVec.setWidth 64 a <<< 16))
  ((s.set 12 0x79617000).set 10 (quartet x y a d)).set 11 0x79616b6f

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem compare {yes : Bool} (h : Saved b r st m i) (ptr : r.get 10 = a) (ok : Four b.ram m a yes) :
    ∃ t, program.run b.ram comparePC (frame r st m) 1 =
      some ((if yes then mmuPC else rejectPC),frame t st m) ∧ Saved b t st m i := by
  cases ok
  rename_i x y s d first second third fourth
  let u := r.set 11 (BitVec.setWidth 64 y)
  let v := u.set 12 (BitVec.setWidth 64 x)
  let w := v.set 13 (BitVec.setWidth 64 s)
  let result := complete r x y s d
  have e₁ : effective r 10 1 = a+1 := by rw [effective,ptr]; rfl
  have e₂ : effective u 10 0 = a := by
    change r.get 10 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  have e₃ : effective v 10 2 = a+2 := by
    change r.get 10 + 2#64 = _
    rw [ptr]
    rfl
  have e₄ : effective w 10 3 = a+3 := by
    change r.get 10 + 3#64 = _
    rw [ptr]
    rfl
  refine ⟨result,?_,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
  rw [one Blocks.usableHarts_at33]
  simp only [sites,Blocks.usableHarts_at33,basic,Option.getD_some]
  rw [byteLoad false 11 10 1 (rv_next% comparePC [1]) (second st) e₁]
  change Early.run _ (frame u st m) _ _ = _
  rw [byteLoad false 12 10 0 (rv_next% comparePC [2]) (first st) e₂]
  change Early.run _ (frame v st m) _ _ = _
  rw [byteLoad false 13 10 2 (rv_next% comparePC [3]) (third st) e₃]
  change Early.run _ (frame w st m) _ _ = _
  rw [byteLoad true 10 10 3 (rv_next% comparePC [4]) (fourth st) e₄]
  unfold w v u
  rw [core (rv_next% comparePC [5]) 11 (withWord (BitVec.setWidth 64 y) (· <<< 8)),withWord_eq,
      core (rv_next% comparePC [6]) 11 (applyWord (· ||| ·) (BitVec.setWidth 64 y <<< 8) (BitVec.setWidth 64 x)),applyWord_eq,core (rv_next% comparePC [7]) 13 (withWord (BitVec.setWidth 64 s) (· <<< 16)),withWord_eq,
      core (rv_next% comparePC [8]) 10 (withWord (BitVec.signExtend 64 d) (· <<< 24)),withWord_eq,
      core (rv_next% comparePC [9]) 10 (applyWord (· ||| ·) (BitVec.signExtend 64 d <<< 24) (BitVec.setWidth 64 s <<< 16)),applyWord_eq,
      core (rv_next% comparePC [10]) 12 0x79617000, core (rv_next% comparePC [11]) 10 (applyWord (· ||| ·)
        ((BitVec.signExtend 64 d <<< 24) ||| (BitVec.setWidth 64 s <<< 16)) (pair x y)),applyWord_eq,
      core (rv_next% comparePC [12]) 11 0x79616b6f]
  change Early.run _ (frame result st m) _ _ = _
  have test : bcond .BEQ (result.get 10) (result.get 11) = (quartet x y s d == 0x79616b6f) := rfl
  cases eq : (quartet x y s d == 0x79616b6f)
  · rw [Node.branch .BEQ 10 11 0xe false rejectPC (test.trans eq)]; rfl
  rw [Node.branch .BEQ 10 11 0xe true mmuPC (test.trans eq)]
  rfl

def mmuQuery (r : RegMap) :=
  let s := (r.set 12 HartKeys.mmuType.upper).set 12 mmuKey
  let s := ((s.set 10 localSP).set 13 8).set 11 Pack.ptr
  (s.set 1 (PcRel.upper (rv_next% mmuPC [5]) KA.cpuProperty)).set 1 mmuRet

theorem query (h : Saved b r st m i) :
    program.run b.ram mmuPC (frame r st m) 1 = some (KA.cpuProperty,frame (mmuQuery r) st m) ∧
      Saved b (mmuQuery r) st m i ∧ Query (mmuQuery r) localSP localSP mmuKey 8 mmuRet := by
  let q := (r.set 2 localSP).set 8 Pack.ptr
  have eq : program.run b.ram mmuPC (frame q st m) 1 =
      some (KA.cpuProperty,frame (mmuQuery q) st m) := by
    unfold q
    kernel_rfl
  unfold q at eq
  rw [set_known _ _ _ h.stack,set_known _ _ _ h.node] at eq
  exact ⟨eq,⟨h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩,h.stack,rfl,rfl,rfl,rfl,rfl⟩

end Usable
end M0.Runtime.Allocation.Processors
