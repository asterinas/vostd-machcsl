import M0.Code.Advance
import M0.Runtime.Metadata.DescriptorRequest
import M0.Runtime.Allocation.Linear

/-! The caller checks the Option tag, rules out an empty range and
prepares the two pointers used by the descriptor initialization loop. -/

namespace M0.Runtime.Metadata.Descriptor
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Allocation Blocks FrameMeta

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : BootConfig} {m : Memory} {r : RegMap} {a : PAddr}

theorem unwrap (ok : r.get 10 = 1) (bank : RamBank) :
    program.step bank returnPC ⟨r,m⟩ =
      some ((rv_pc% KA.frameMeta [122]),⟨r.set 12 1,m⟩) := by
  have eq : program.step bank returnPC ⟨r,m⟩ =
      (Act.run (rv_next% returnPC [1]) (rv_pc% KA.frameMeta [122]) ⟨r.set 12 1,m⟩
        (.core (.simple (.branch .BNE 10 12 0x56e))) bank).bind (suffixRun frameMeta_at120 2 bank) := by
    kernel_rfl
  have test : MachCSL.bcond .BNE ((r.set 12 1).get 10) ((r.set 12 1).get 12) = false := by
    change (r.get 10 != (1 : PAddr)) = false
    rw [ok]; rfl
  rw [eq,branch (pc := (rv_next% returnPC [1])) (k := 0x56e) test]
  rfl

theorem nonempty (v : b.Valid) (size : r.get 19 = frames b) :
    program.step b.ram (rv_pc% KA.frameMeta [122]) ⟨r,m⟩ =
      some ((rv_pc% KA.frameMeta [123]),⟨r,m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.frameMeta [122]) ⟨r,m⟩ =
      (Act.run (rv_pc% KA.frameMeta [122]) (rv_pc% KA.frameMeta [123]) ⟨r,m⟩
        (.core (.simple (.branch .BEQ 19 0 0x3a))) b.ram).bind (suffixRun frameMeta_at122 1 b.ram) := by
    kernel_rfl
  have test : MachCSL.bcond .BEQ (r.get 19) (r.get 0) = false := by
    change (r.get 19 == (0 : PAddr)) = false
    rw [size]
    exact beq_eq_false_iff_ne.mpr fun e => by have := (sizes v).1; rw [e] at this; contradiction
  rw [eq,branch (pc := (rv_pc% KA.frameMeta [122])) (k := 0x3a) (s := 19) (t := 0) (r := r) test]
  rfl

def headPtr (a : PAddr) := direct a + 56
def stopPtr (a : PAddr) (b : BootConfig) := (frames b <<< 6) + headPtr a
def prepared (r : RegMap) (a : PAddr) (b : BootConfig) :=
  ((((((r.set 10 (-1)).set 12 0xffff800000000000).set 12 (direct a)).set 12
    (headPtr a)).set 13 (frames b <<< 6)).set 13 (stopPtr a b))

theorem pointers (data : r.get 11 = a) (size : r.get 19 = frames b) :
    program.step b.ram (rv_pc% KA.frameMeta [123]) ⟨r,m⟩ =
      some (loopPC,⟨prepared r a b,m⟩) := by
  let addr := applyWord (· + ·) 0xffff800000000000 (r.get 11)
  let ptr := applyWord (· + ·) addr 56
  let bytes := withWord (r.get 19) fun x => x <<< 6
  have eq : program.step b.ram (rv_pc% KA.frameMeta [123]) ⟨r,m⟩ =
      some (loopPC,⟨((((((r.set 10 (-1)).set 12 0xffff800000000000).set 12 addr).set 12 ptr).set 13
        bytes).set 13 (applyWord (· + ·) bytes ptr)),m⟩) := by
    unfold bytes ptr addr
    kernel_rfl
  simp only [bytes,ptr,addr,applyWord_eq,withWord_eq,data,size] at eq
  exact eq

theorem finish (v : b.Valid) {t : RegMap} (ret : Returns (request r b) t a) :
    program.run b.ram returnPC ⟨t,m⟩ 3 =
      some (loopPC,⟨prepared (t.set 12 1) a b,m⟩) := by
  have size : (t.set 12 1).get 19 = frames b := ret.saved 19 (by decide)
  have data : (t.set 12 1).get 11 = a := ret.data
  exact first (unwrap ret.some _) (first (nonempty v size) (first (k := 0) (pointers data size) rfl))

end M0.Runtime.Metadata.Descriptor
