import M0.Runtime.Format.Unlock.Spec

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

theorem releaseWord (sep : View.separated m) (old : Word m Rust.serialPA 4 0x102) :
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
    obtain ⟨away,within⟩ := View.separated_cons.mp sep
    have skip : s.covers lockByte 1 ≠ true := by
      obtain ⟨q,hq,full⟩ := View.required tail
      obtain ⟨other,mem,rfl⟩ := List.mem_map.mp hq
      have disjoint := away _ mem
      intro byte
      have here := View.inside_iff.mpr byte
      simp only [View.Interval.inside,View.Interval.apart] at here disjoint full
      omega
    obtain ⟨⟨v,hv⟩,new⟩ := ih within tail
    rw [release,put,ite_eq_right skip]
    exact ⟨⟨v,(cons_word skip).mpr hv⟩,(cons_word hit).mpr new⟩

theorem release_memory (ys : Bytes) (m : Memory) :
    release (Node.Cpus.memory ys m) = Node.Cpus.memory ys (release m) := by kernel_rfl

private theorem unlock (port : r.get 8 = KA.serialPort) (disabled : r.get 9 = 0)
    (status : r.get 10 = 0) (byte : Has (Node.Cpus.memory ys m) lockByte 1) :
    Early.run entry (frame r ys m) unlockSites Allocation.imageBank =
      some (popPC,frame r ys (release m)) := by
  have guard :
      Early.run entry (frame (r.set 10 0) ys m) unlockSites Allocation.imageBank =
        (Act.run (KA.writeLog+0xea) (KA.writeLog+0xee) (frame (r.set 10 0) ys m)
          (.store .sb 8 0 1) Allocation.imageBank).bind
          (fun q => Early.run q.1 q.2 (unlockSites.drop 3) Allocation.imageBank) := by
    kernel_rfl
  rw [set_known _ _ _ status] at guard
  have stored := Allocation.store (bank := Allocation.imageBank) (op := .sb) (pc := KA.writeLog+0xea)
    (npc := KA.writeLog+0xee) (r := r) (rs := 8) (rt := 0) (k := 1)
    (va := KA.serialPort+1) (by rw [port];rfl) (by rfl) (by decide +kernel) byte
  change Act.run _ _ (frame r ys m) _ _ = some (KA.writeLog+0xee,
    ⟨r,release (Node.Cpus.memory ys m)⟩) at stored
  rw [guard,stored,release_memory,Option.bind_some]
  have skip :
      Early.run (KA.writeLog+0xee) (frame (r.set 9 0) ys (release m))
        (unlockSites.drop 3) Allocation.imageBank =
        some (popPC,frame (r.set 9 0) ys (release m)) := by kernel_rfl
  rw [set_known _ _ _ disabled] at skip
  exact skip

private theorem pop (sp : r.get 2 = logSP) (ra : read ys 0x3de8 8 = resumePC) (m : Memory) :
    Early.run popPC (frame r ys m) popSites Allocation.imageBank =
      some (resumePC,frame (regs r ys) ys m) := by
  have h : Early.run popPC (frame (r.set 2 logSP) ys m) popSites Allocation.imageBank =
      some (resumePC,frame (regs (r.set 2 logSP) ys) ys m) := by
    dsimp only [popSites]
    rw [load .ld 1 2 104 (logSP+104) (popPC+2) (stackWord _ ra),
        load .ld 8 2 96 (logSP+96) (popPC+4)
          (stackWord _ (show read ys 0x3de0 8 = _ from rfl)),
        load .ld 9 2 88 (logSP+88) (popPC+6)
          (stackWord _ (show read ys 0x3dd8 8 = _ from rfl))]
    kernel_rfl
  rw [set_known _ _ _ sp] at h
  exact h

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
  exact ⟨Early.run_chain (unlock port disabled status ⟨_,live⟩) (pop sp ra _),
    rfl,gp,limit,rfl,rfl,rfl,status,new,writes,shape⟩

end M0.Runtime.Format.Console.Unlock
