import M0.Code.Advance
import M0.Runtime.Allocation.LookupStep

/-! The property decoder returned a nonempty name. First compare the
lengths. Unequal lengths bypass the call to memcmp. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def sizePC := rv_pc% KA.cpuProperty [67]
def comparePC := rv_pc% KA.cpuProperty [69]
def matchPC := rv_pc% KA.cpuProperty [74]
def skipPC := rv_pc% KA.cpuProperty [76]
def flagPC := rv_pc% KA.cpuProperty [78]
def popPC := rv_pc% KA.cpuProperty [82]
def copyPC := rv_pc% KA.cpuProperty [94]

def dest (r : RegMap) (n : PAddr) := if n ≠ r.get 13 then skipPC else comparePC

def named (r : RegMap) (p n : PAddr) := (r.set 19 p).set 10 n

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {u : RegMap} {p : PAddr}

theorem name (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (m : Memory) (ptr : read st (off+80) 8 = p) (nz : p ≠ 0) :
    program.run c.bank afterPC (frame u st m) 1 = some (sizePC,frame (u.set 19 p) st m) := by
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have before := l.before
  have cond : bcond .BEQ ((u.set 19 p).get 19) ((u.set 19 p).get 0) = false :=
    beq_eq_false_iff_ne.mpr nz
  rw [one Blocks.cpuProperty_at65]
  simp only [sites,Blocks.cpuProperty_at65,basic,Option.getD_some]
  rw [Ascii.restoreAt c 19 off 80 (rv_next% afterPC [1]) p h.sp l.aligned (by omega) ptr,
      Runtime.Stack.branch .BEQ 19 0 0x28 false sizePC cond]
  rfl

theorem size (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (m : Memory) (p : PAddr) (len : read st (off+88) 8 = n) :
    program.run c.bank sizePC (frame (u.set 19 p) st m) 1 =
      some (dest r n,frame (named u p n) st m) := by
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have before := l.before
  rw [one Blocks.cpuProperty_at67]
  simp only [sites,Blocks.cpuProperty_at67,basic,Option.getD_some]
  rw [Ascii.restoreAt c 10 off 88 (rv_next% sizePC [1]) n (by exact h.sp) l.aligned (by omega) len]
  change Early.run _ (frame (named u p n) st m) _ _ = _
  by_cases neq : n ≠ r.get 13
  · have cond : bcond .BNE ((named u p n).get 10) ((named u p n).get 9) = true := by
      change (n != u.get 9) = true
      rw [h.len]
      exact bne_iff_ne.mpr neq
    rw [Runtime.Stack.branch .BNE 10 9 0x16 true skipPC cond,dest,ite_eq_left neq]
    rfl
  have cond : bcond .BNE ((named u p n).get 10) ((named u p n).get 9) = false := by
    change (n != u.get 9) = false
    rw [h.len,Decidable.of_not_not neq]
    simp
  rw [Runtime.Stack.branch .BNE 10 9 0x16 false comparePC cond,dest,ite_eq_right neq]
  rfl

theorem gate (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (m : Memory) {key : Fdt.Name} (data : Parsed st (off+80) pa dt j key)
    (nz : keyVA pa dt (keyOff dt j) ≠ 0) :
    ∃ v, program.run c.bank afterPC (frame u st m) 2 =
        some (dest r (Node.Name.index key.length),frame v st m) ∧
      Regs r v off ∧ v.get 19 = keyVA pa dt (keyOff dt j) := by
  have first := name c l h m data.name nz
  have last := size c l h m (keyVA pa dt (keyOff dt j)) data.size
  exact ⟨_,Program.chain first last,⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩,rfl⟩

end M0.Runtime.Allocation.Processors.Lookup
