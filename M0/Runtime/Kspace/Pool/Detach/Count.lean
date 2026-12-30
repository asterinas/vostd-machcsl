import M0.Code.Project
import M0.Runtime.Kspace.Pool.Detach.Code
import M0.Runtime.Kspace.Pool.Detach.Preserve
import M0.Runtime.Kspace.Pool.Detach.State
import M0.Runtime.Metadata.Unused.Check

/-! Recover the physical page from its descriptor cursor. The page
alignment proves that the emitted AND leaves the scaled address
unchanged. The final addition is performed by either successor. -/
namespace M0.Runtime.Kspace.Pool.Detach
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (Read core branch)
open Insertion (field)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s : State} {req k cap : Nat} {a id base : PAddr} {xs : List PAddr}

theorem unbias (a : PAddr) : Unused.cursor a + ((1 : PAddr) <<< 45) = a >>> 6 := by
  rw [Unused.cursor,BitVec.add_assoc,show Setup.metaBase + ((1 : PAddr) <<< 45) = 0#64 by decide,
    BitVec.add_zero]

theorem masked (aligned : a.toNat % 4096 = 0) :
    (a >>> 6) &&& ((-4096 : PAddr) >>> 6) = a >>> 6 := by
  have keep : a &&& (-4096) = a := by
    have eq := BitVec.and_or_distrib_left (x := a) (y := 4095) (z := -4096)
    rw [show (4095 : PAddr) ||| (-4096) = BitVec.allOnes 64 by decide,BitVec.and_allOnes,
      Unused.pageBits aligned,show (0 : PAddr) = 0#64 by rfl,BitVec.zero_or] at eq
    exact eq.symm
  rw [← BitVec.ushiftRight_and_distrib,keep]

theorem address (aligned : a.toNat % 4096 = 0) :
    ((1 : PAddr) <<< 51) + (Unused.cursor a <<< 6) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,show ((1 : PAddr) <<< 51).toNat = 2^51 by decide,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Unused.cursor,BitVec.toNat_add,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show Setup.metaBase.toNat = 2^64 - 2^45 by decide]
  omega

theorem decrement (a : PAddr) (xs : List PAddr) :
    BitVec.ofNat 64 (a::xs).length + (-1) = BitVec.ofNat 64 xs.length := by
  rw [List.length_cons,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

def afterCount (r : RegMap) (a : PAddr) (xs : List PAddr) :=
  let r := ((r.set 14 (BitVec.ofNat 64 (a::xs).length)).set 13 ((1 : PAddr) <<< 45)).set 12 (a >>> 6)
  let r := ((r.set 13 (-4096)).set 13 ((-4096 : PAddr) >>> 6)).set 21 (-1)
  let r := ((r.set 12 (a >>> 6)).set 20 Setup.metaBase).set 14 (BitVec.ofNat 64 xs.length)
  r.set 20 (Unused.cursor a)

def counted (base : PAddr) (b : BootConfig) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) : State :=
  ⟨afterCount (shifted base s k a xs).regs a xs,shorten base b k a xs s.mem⟩

variable (src : Target)

theorem countAt {r : RegMap} {m : Memory} (tbl : Insertion.Table base cap) (lim : k < cap) (aligned : a.toNat % 4096 = 0)
    (list : r.get 11 = Insertion.bucketVA base k) (ptr : r.get 12 = Unused.cursor a)
    (one : r.get 13 = 1) (length : Word m (field base k 16) 8 (BitVec.ofNat 64 (a::xs).length)) :
    Early.run src.countPC ⟨r,m⟩ src.count imageBank =
      some (src.tagPC,⟨afterCount r a xs,put (field base k 16) 8 (BitVec.ofNat 64 xs.length) m⟩) := by
  have rd : Read imageBank m (Insertion.bucketVA base k + 16) 8
      (BitVec.ofNat 64 (a::xs).length) := ⟨tbl.legalAt k lim 16,length⟩
  have sh : r.get 13 <<< 45 = ((1 : PAddr) <<< 45) := by rw [one]
  have add : r.get 12 + ((1 : PAddr) <<< 45) = a >>> 6 := by rw [ptr,unbias]
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Remove.count) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.count) (by kernel_rfl)
  all_goals erw [PadIntegral.load (op := .ld) rd (by exact congrArg (· + 16) list),
    Segment.shl ((1 : PAddr) <<< 45) (by exact sh),
    Segment.add (a >>> 6) (by exact add),
    core 13 (-4096),Segment.shr ((-4096 : PAddr) >>> 6),core 21 (-1),
    Segment.mask (a >>> 6) (by exact masked aligned),
    Segment.shl Setup.metaBase (by exact (by decide +kernel : (-1 : PAddr) <<< 45 = Setup.metaBase)),
    Steps.addi (BitVec.ofNat 64 xs.length) (by exact decrement a xs),
    Segment.add (Unused.cursor a) (by exact BitVec.add_comm _ _),
    Segment.store (op := .sd) rd.1 ⟨_,length⟩ (BitVec.ofNat 64 xs.length)
      (by exact congrArg (· + 16) list)]
  all_goals rfl

theorem countRun (h : Ready b s req k a xs id base cap)
    (length : Word (unlink base b k a xs s.mem) (field base k 16) 8 (BitVec.ofNat 64 (a::xs).length)) :
    Early.run src.countPC (cleared base b s k a xs) src.count imageBank =
      some (src.tagPC,counted base b s k a xs) :=
  countAt src (r := (shifted base s k a xs).regs) h.table h.small h.bucket.chain.1.frame.aligned
    (by cases xs <;> rfl) (by cases xs <;> rfl) (by cases xs <;> rfl) length

def untagged (base : PAddr) (b : BootConfig) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) : State :=
  ⟨(counted base b s k a xs).regs,detach base b k a xs s.mem⟩

def result (base : PAddr) (b : BootConfig) (s : State) (k : Nat) (a : PAddr) (xs : List PAddr) : State :=
  (untagged base b s k a xs).set 11 (Unused.cursor a <<< 6)

theorem testAt {r : RegMap} {m : Memory} (lo : req ≤ k) (hi : k < 32)
    (left : r.get 9 = BitVec.ofNat 64 req) (right : r.get 18 = BitVec.ofNat 64 k)
    (addr : r.get 20 = Unused.cursor a) :
    Early.run src.testPC ⟨r,m⟩ src.test imageBank =
      some (src.exitPC req k,⟨r.set 11 (Unused.cursor a <<< 6),m⟩) := by
  have cond : bcond .BGEU (BitVec.ofNat 64 req) (BitVec.ofNat 64 k) = decide (req = k) := by
    rw [Bool.eq_iff_iff,bcond,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,BitVec.ult_iff_toNat_lt,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,decide_eq_true_eq]
    omega
  rw [← left,← right] at cond
  let dst := src.exactPC
  cases src
  case' shared => apply Instruction.link (ops := rv_ops% Remove.test) (by kernel_rfl)
  case' hart => apply Instruction.link (ops := rv_ops% Hart.test) (by kernel_rfl)
  all_goals erw [Segment.shl (Unused.cursor a <<< 6) (by exact congrArg (fun x : PAddr => x <<< (6 : Nat)) addr),
    branch (dest := dst) (decide (req = k)) (by decide +kernel) (by exact cond) (by rfl)]
  all_goals simp only [decide_eq_true_eq]
  all_goals rfl

theorem testRun (h : Ready b s req k a xs id base cap) :
    Early.run src.testPC (untagged base b s k a xs) src.test imageBank =
      some (src.exitPC req k,result base b s k a xs) :=
  testAt src (r := (counted base b s k a xs).regs) (m := detach base b k a xs s.mem) (a := a) h.le h.bound
    (by cases xs <;> exact h.requested) (by cases xs <;> exact h.selected) rfl

end M0.Runtime.Kspace.Pool.Detach
