import M0.Runtime.Allocation.UsableCall

/-! Compare all four bytes of "okay" against the linked immediate and
pass the same node to the mmu-type query. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def comparePC := KA.usableHarts+0x5a
def statusDone := KA.usableHarts+0x2c

structure Okay (bank : RamBank) (m : Memory) (a : PAddr) : Prop where
  o : ∀ st, ByteAt bank st m a 111
  k : ∀ st, ByteAt bank st m (a+1) 107
  letterA : ∀ st, ByteAt bank st m (a+2) 97
  y : ∀ st, ByteAt bank st m (a+3) 121

def afterOkay (r : RegMap) :=
  (((((r.set 11 107).set 12 111).set 13 97).set 10 121).set 11 0x6b00).set 11 0x6b6f

def complete (r : RegMap) :=
  let q := (((afterOkay r).set 13 0x610000).set 10 0x79000000).set 10 0x79610000
  ((q.set 12 0x79617000).set 10 0x79616b6f).set 11 0x79616b6f

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

theorem compare (h : Saved b r st m i) (ptr : r.get 10 = a) (ok : Okay b.ram m a) :
    program.run b.ram comparePC (frame r st m) 1 = some (mmuPC,frame (complete r) st m) ∧
      Saved b (complete r) st m i := by
  let u := r.set 11 107
  let v := u.set 12 111
  let w := v.set 13 97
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
  refine ⟨?_,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
  rw [one Blocks.b110]
  simp only [sites,Blocks.b110,basic,Option.getD_some]
  rw [byteLoad false 11 10 1 (comparePC+4) (ok.k st) e₁]
  change Early.run _ (frame u st m) _ _ = _
  rw [byteLoad false 12 10 0 (comparePC+8) (ok.o st) e₂]
  change Early.run _ (frame v st m) _ _ = _
  rw [byteLoad false 13 10 2 (comparePC+12) (ok.letterA st) e₃]
  change Early.run _ (frame w st m) _ _ = _
  rw [byteLoad true 10 10 3 (comparePC+16) (ok.y st) e₄]
  rfl

def mmuQuery (r : RegMap) :=
  let s := (r.set 12 (mmuPC+0x1a000)).set 12 mmuKey
  let s := ((s.set 10 localSP).set 13 8).set 11 Pack.ptr
  (s.set 1 (mmuPC+14+0x16000)).set 1 mmuRet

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
