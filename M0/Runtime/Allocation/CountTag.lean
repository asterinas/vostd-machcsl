import M0.Runtime.Allocation.CountPrefix

/-! Check the CPU node tag using only the first four bytes and the
short-name length, followed by a full three-byte memcmp. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Tag (b : BootConfig) (m : Memory) (a len : PAddr) : Prop where
  length : Word m Name.lengthPA 8 len
  lower : 3 < len.toNat
  upper : len.toNat ≤ 15
  cpu : Cpu b m a
  mark : Byte b m (a+3) 64
  key : Cpu b m Processors.key

namespace Name

def tested (r : RegMap) (a len : PAddr) :=
  (Compare.matched (matched (marked (started r a len)) a)).set 10 0

variable {b : BootConfig} {r : RegMap} {m : Memory} {a len : PAddr} {i : Nat}

theorem test (h : Live r i) (ptr : r.get 20 = a) (tag : Tag b m a len) :
    let s := matched (marked (started r a len)) a
    program.run b.ram KA.memcmp ⟨s,m⟩ 9 = some (buildPC,⟨tested r a len,m⟩) ∧
      Live (tested r a len) i ∧ (tested r a len).get 20 = a ∧ (tested r a len).get 27 = len := by
  let s := matched (marked (started r a len)) a
  have mem := Compare.cpu (r := s) rfl tag.cpu tag.key
  rw [show jumpPc (s.get 1) = (rv_pc% KA.processorCount [98]) by
    change jumpPc (rv_pc% KA.processorCount [98]) = _
    decide +kernel] at mem
  have step (q : RegMap) : program.step b.ram (rv_pc% KA.processorCount [98]) ⟨q.set 10 0,m⟩ =
      some (buildPC,⟨(q.set 10 0).set 10 0,m⟩) := by kernel_rfl
  have after : (Compare.matched s).get 10 = 0 := rfl
  have ok := step (Compare.matched s)
  rw [set_known _ _ _ after] at ok
  exact ⟨transfer mem (first (k := 0) ok rfl),
    ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,ptr,rfl⟩

theorem run {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (ptr : r.get 20 = a) (tag : Tag b m a len) :
    program.run b.ram nodePC ⟨r,m⟩ 26 = some (buildPC,⟨tested r a len,m⟩) ∧
      Live (tested r a len) i ∧ (tested r a len).get 20 = a ∧ (tested r a len).get 27 = len := by
  have head := enter p h ptr tag.length (by have := tag.lower; omega) tag.upper
  have found := cpu (r := started r a len) tag.cpu tag.mark h.marker rfl rfl tag.lower tag.upper
  have before := prefixKey h ptr tag.mark tag.lower
  obtain ⟨last,facts⟩ := test h ptr tag
  exact ⟨transfer head (transfer found (transfer before last)),facts⟩

end Name
end M0.Runtime.Allocation.Processors
