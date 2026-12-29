import M0.Code.Advance
import M0.Runtime.Format.Unlock.Spec
import M0.Runtime.PadIntegral.Steps

/-! The serial word contains the current Once state in byte zero and
the held lock in byte one. Separated spans rule out a short earlier
span shadowing the byte store but missing the full word. -/
namespace M0.Runtime.Format.Console.Unlock
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped FrameMeta
open Node (frame)
open Report (Word)
open Allocation (Has put head_word cons_word)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {r : RegMap} {ys : Bytes} {m : Memory} {b : BootConfig}

private theorem byteOffset : lockByte.toNat = Rust.serialPA.toNat + 1 := by decide +kernel

private theorem releaseSpan {s : Span} (hit : s.covers Rust.serialPA 4 = true)
    (old : s.read Rust.serialPA 4 = 0x102) :
    (s.set lockByte 1 (some 0)).read Rust.serialPA 4 = 2 := by
  have p : s.offset lockByte = s.offset Rust.serialPA + 1 := by
    simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit
    rw [Span.offset,Span.offset,byteOffset]
    omega
  apply Allocation.read_word
  intro j hj
  have h := nth_read s.bytes (s.offset Rust.serialPA) 4 j hj
  change nthByte (s.read Rust.serialPA 4) j = _ at h
  rw [old] at h
  change write s.bytes (s.offset lockByte) 1 0 (s.offset Rust.serialPA+j) = _
  rw [write,p]
  split
  · obtain rfl : j = 1 := by omega
    rw [Nat.sub_self]
    decide +kernel
  rw [← h]
  have cases : j = 0 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

/-- The 4-byte word and its lock byte must select the same backing span. -/
def NoShadow (m : Memory) :=
  ∀ s ∈ m, s.covers lockByte 1 = true → s.covers Rust.serialPA 4 = true

theorem noShadow (sep : View.separated m) (old : Word m Rust.serialPA 4 0x102) : NoShadow m := by
  obtain ⟨q,hq,full⟩ := View.required old
  intro s hs byte
  have pair := List.Pairwise.forall_of_forall_of_flip (l := m.map View.area)
    (R := fun x y => x.apart y ∨ x = y) (fun x _ => Or.inr rfl)
    (List.Pairwise.imp (fun h => Or.inl h) sep)
    (List.Pairwise.imp (fun h => Or.inl (Or.symm h)) sep)
  rcases pair (List.mem_map_of_mem hs) hq with disjoint | eq
  · have here := View.inside_iff.mpr byte
    have off := byteOffset
    simp only [View.Interval.inside,View.Interval.apart] at here disjoint full
    omega
  exact View.inside_iff.mp (eq.symm ▸ full)

theorem releaseWordAt (sep : NoShadow m) (old : Word m Rust.serialPA 4 0x102) :
    Has m lockByte 1 ∧ Word (release m) Rust.serialPA 4 2 := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    have off := byteOffset
    by_cases hit : s.covers Rust.serialPA 4 = true
    · have byte : s.covers lockByte 1 = true := by
        simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit ⊢
        omega
      rw [release,put,ite_eq_left byte]
      exact ⟨⟨_,(head_word byte).mpr rfl⟩,(head_word (s := s.set lockByte 1 (some 0)) hit).mpr
        (releaseSpan hit ((head_word hit).mp old))⟩
    have tail := (cons_word hit).mp old
    obtain ⟨covers,within⟩ := List.forall_mem_cons.mp sep
    have skip : s.covers lockByte 1 ≠ true := fun byte => hit (covers byte)
    obtain ⟨⟨v,hv⟩,new⟩ := ih within tail
    rw [release,put,ite_eq_right skip]
    exact ⟨⟨v,(cons_word skip).mpr hv⟩,(cons_word hit).mpr new⟩

theorem releaseWord (sep : View.separated m) (old : Word m Rust.serialPA 4 0x102) :
    Has m lockByte 1 ∧ Word (release m) Rust.serialPA 4 2 :=
  releaseWordAt (noShadow sep old) old

theorem release_memory (ys : Bytes) (m : Memory) :
    release (Node.Cpus.memory ys m) = Node.Cpus.memory ys (release m) := by kernel_rfl

private theorem unlock (port : r.get 8 = KA.serialPort) (disabled : r.get 9 = 0)
    (status : r.get 10 = 0) (byte : Has m lockByte 1) :
    Early.run entry ⟨r,m⟩ unlockSites Allocation.imageBank =
      some (popPC,⟨r,release m⟩) := by
  have guard :
      Early.run entry ⟨r.set 10 0,m⟩ unlockSites Allocation.imageBank =
        (Act.run (rv_pc% KA.writeLog [77]) (rv_pc% KA.writeLog [78]) ⟨r.set 10 0,m⟩
          (.store .sb 8 0 1) Allocation.imageBank).bind
          (fun q => Early.run q.1 q.2 (unlockSites.drop 3) Allocation.imageBank) := by
    kernel_rfl
  rw [set_known _ _ _ status] at guard
  have stored := Allocation.store (bank := Allocation.imageBank) (op := .sb) (pc := (rv_pc% KA.writeLog [77]))
    (npc := (rv_pc% KA.writeLog [78])) (r := r) (rs := 8) (rt := 0) (k := 1)
    (va := KA.serialPort+1) (by rw [port];rfl) (by rfl) (by decide +kernel) byte
  change Act.run _ _ ⟨r,m⟩ _ _ = some ((rv_pc% KA.writeLog [78]),
    ⟨r,release m⟩) at stored
  rw [guard,stored,Option.bind_some]
  have skip :
      Early.run (rv_pc% KA.writeLog [78]) ⟨r.set 9 0,release m⟩
        (unlockSites.drop 3) Allocation.imageBank =
        some (popPC,⟨r.set 9 0,release m⟩) := by kernel_rfl
  rw [set_known _ _ _ disabled] at skip
  exact skip

private def popOps : List Instruction :=
  [⟨popPC,(rv_next% popPC [1]),.load .ld 1 2 104⟩,
   ⟨(rv_next% popPC [1]),(rv_next% popPC [2]),.load .ld 8 2 96⟩,
   ⟨(rv_next% popPC [2]),(rv_next% popPC [3]),.load .ld 9 2 88⟩,
   ⟨(rv_next% popPC [3]),(rv_next% popPC [4]),.core (.simple (.addi 2 2 112))⟩,
   ⟨(rv_next% popPC [4]),(rv_next% popPC [5]),.core (.jalr 0 1 0)⟩]

private theorem popDecoded : popSites.map Site.instruction = popOps := by kernel_rfl

def restored (r : RegMap) (caller ra fp saved : PAddr) :=
  (((r.set 1 ra).set 8 fp).set 9 saved).set 2 caller

/-- The release and epilogue support different caller stack frames.
Only the three saved words must be readable after the byte release. -/
theorem runAt {sp caller ra fp saved : PAddr}
    (base : r.get 2 = sp) (parent : sp+112 = caller) (even : jumpPc ra = ra)
    (port : r.get 8 = KA.serialPort) (disabled : r.get 9 = 0) (status : r.get 10 = 0)
    (byte : Has m lockByte 1)
    (link : PadIntegral.Read Allocation.imageBank (release m) (sp+104) 8 ra)
    (s0 : PadIntegral.Read Allocation.imageBank (release m) (sp+96) 8 fp)
    (s1 : PadIntegral.Read Allocation.imageBank (release m) (sp+88) 8 saved) :
    Early.run entry ⟨r,m⟩ sites Allocation.imageBank =
      some (ra,⟨restored r caller ra fp saved,release m⟩) := by
  apply Early.run_chain (unlock port disabled status byte)
  apply Instruction.link popDecoded
  unfold popOps
  erw [PadIntegral.load (op := .ld) link (congrArg (·+104) base),
    PadIntegral.load (op := .ld) s0 (congrArg (·+96) base),
    PadIntegral.load (op := .ld) s1 (congrArg (·+88) base),
    PadIntegral.adjust caller (by change r.get 2 + 112 = _; rw [base,parent]),
    PadIntegral.jump (dest := ra) (by exact even)]
  rfl

theorem run (sp : r.get 2 = logSP) (gp : bootGP r) (port : r.get 8 = KA.serialPort)
    (disabled : r.get 9 = 0) (limit : r.get 18 = b.limit) (status : r.get 10 = 0)
    (sep : View.separated (Node.Cpus.memory ys m))
    (serial : Word (Node.Cpus.memory ys m) Rust.serialPA 4 0x102)
    (ra : read ys 0x3de8 8 = resumePC) :
    Early.run entry (frame r ys m) sites Allocation.imageBank =
      some (resumePC,frame (regs r ys) ys (release m)) ∧ Post b ys m (regs r ys) (release m) := by
  obtain ⟨byte,new⟩ := releaseWord sep serial
  have writes := Allocation.Writes.store (Node.Cpus.memory ys m) lockByte 1 0
  obtain ⟨_,live⟩ := byte
  have shape := View.shape (Allocation.write_ok live 0)
  change Allocation.Writes _ (release (Node.Cpus.memory ys m)) _ _ at writes
  change (release (Node.Cpus.memory ys m)).map View.area = _ at shape
  rw [release_memory] at new writes shape
  refine ⟨?_,rfl,gp,limit,rfl,rfl,rfl,status,new,writes,shape⟩
  have back := runAt (caller := metaSP) (ra := resumePC) (fp := read ys 0x3de0 8)
    (saved := read ys 0x3dd8 8) sp (by decide +kernel) (by decide +kernel)
    port disabled status ⟨_,live⟩
    (by rw [release_memory]; exact ⟨by decide +kernel,stackWord _ ra⟩)
    (by rw [release_memory]; exact ⟨by decide +kernel,stackWord _ rfl⟩)
    (by rw [release_memory]; exact ⟨by decide +kernel,stackWord _ rfl⟩)
  rw [release_memory] at back
  exact back

end M0.Runtime.Format.Console.Unlock
