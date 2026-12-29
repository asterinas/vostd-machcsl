import M0.Runtime.Allocation.CountReg

/-! Check each load in both successful branches of as_usize. After
the bytes have been read, the linked register-only suffix constructs
the result and returns the Some discriminant. -/

namespace M0.Runtime.Allocation.Processors.Cell
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

private def piece (n : Nat) := if n = 8 then nodeUsize_at30 else nodeUsize_at6

private def finishPC (n : Nat) := readPC n + BitVec.ofNat 64 (4*n)

private def after (n : Nat) (bank : RamBank) (r : RegMap) (m : Memory) :=
  ((suffixRun (piece n) n bank (finishPC n,⟨r,m⟩)).getD (0,⟨r,m⟩)).2.regs

variable {b : BootConfig} {r : RegMap} {m : Memory} {i n : Nat} {a : PAddr}

private theorem finish (width : n = 4 ∨ n = 8) (h : Live r i) (bank : RamBank)
    (m : Memory) (link : r.get 1 = ret) :
    suffixRun (piece n) n bank (finishPC n,⟨r,m⟩) = some (ret,⟨after n bank r m,m⟩) ∧
      Live (after n bank r m) i ∧ (after n bank r m).get 10 = 1 := by
  have eq : suffixRun (piece n) n bank (finishPC n,⟨r.set 1 ret,m⟩) =
      some (ret,⟨after n bank (r.set 1 ret) m,m⟩) := by
    rcases width with rfl | rfl <;> kernel_rfl
  rw [set_known _ _ _ link] at eq
  rcases width with rfl | rfl <;>
    exact ⟨eq,⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,rfl⟩

private def byteValue (signed : Bool) (x : BitVec 8) : PAddr :=
  if signed then Load.lb.extend x else Load.lbu.extend x

/-- Peel one actual byte load. Its opcode, destination and displacement
are checked against the corresponding decoded suffix. -/
private theorem readByte {j : Nat} {x : BitVec 8} (p : Replay.Piece)
    (skip : Nat) (pc : PAddr) (d : Reg) (arg : r.get 10 = a)
    (h : Byte b m (a + BitVec.ofNat 64 j) x) (signed := false)
    (align : BitVec.signExtend 64 (BitVec.ofNat 12 j) = BitVec.ofNat 64 j := by kernel_rfl)
    (nz : d ≠ 0 := by decide)
    (site : suffixRun p skip b.ram (pc,⟨r,m⟩) =
      (Act.run pc (pc+4) ⟨r,m⟩
        (.load (if signed then .lb else .lbu) d 10 (BitVec.ofNat 12 j)) b.ram).bind
          (suffixRun p (skip+1) b.ram) := by kernel_rfl) :
    suffixRun p skip b.ram (pc,⟨r,m⟩) =
      suffixRun p (skip+1) b.ram (pc+4,⟨r.set d (byteValue signed x),m⟩) := by
  rw [site]
  have addr : r.get 10 + BitVec.signExtend 64 (BitVec.ofNat 12 j) = a + BitVec.ofNat 64 j := by
    rw [arg,align]
  cases signed
  · simp only [Bool.false_eq_true,ite_false,load (op := .lbu) addr rfl h.legal h.read nz,
      Option.bind_some,byteValue]
  · simp only [ite_true,load (op := .lb) addr rfl h.legal h.read nz,Option.bind_some,byteValue]

theorem read (h : Live r i) (data : Data b m a n) (link : r.get 1 = ret) (arg : r.get 10 = a) :
    ∃ q, program.step b.ram (readPC n) ⟨r,m⟩ = some (ret,⟨q,m⟩) ∧ Live q i ∧ q.get 10 = 1 := by
  rcases data.width with rfl | rfl
  · have entry : program.step b.ram (readPC 4) ⟨r,m⟩ =
        suffixRun nodeUsize_at6 0 b.ram (readPC 4,⟨r,m⟩) := by kernel_rfl
    obtain ⟨x1,h1⟩ := data.bytes 1 (by decide)
    obtain ⟨x2,h2⟩ := data.bytes 2 (by decide)
    obtain ⟨x0,h0⟩ := data.bytes 0 (by decide)
    obtain ⟨x3,h3⟩ := data.bytes 3 (by decide)
    let s1 := r.set 11 (byteValue false x1)
    let s2 := s1.set 12 (byteValue false x2)
    let s3 := s2.set 13 (byteValue false x0)
    let s4 := s3.set 10 (byteValue true x3)
    have live : Live s4 i :=
      ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
    obtain ⟨run,post⟩ := finish (n := 4) (by decide) live b.ram m link
    refine ⟨_,?_,post⟩
    erw [entry,
      readByte (r := r) nodeUsize_at6 0 (readPC 4) 11 arg h1,
      readByte (r := s1) nodeUsize_at6 1 (readPC 4+4) 12 arg h2,
      readByte (r := s2) nodeUsize_at6 2 (readPC 4+8) 13 arg h0,
      readByte (r := s3) nodeUsize_at6 3 (readPC 4+12) 10 arg h3 true]
    exact run
  · have entry : program.step b.ram (readPC 8) ⟨r,m⟩ =
        suffixRun nodeUsize_at30 0 b.ram (readPC 8,⟨r,m⟩) := by kernel_rfl
    obtain ⟨x1,h1⟩ := data.bytes 1 (by decide)
    obtain ⟨x2,h2⟩ := data.bytes 2 (by decide)
    obtain ⟨x3,h3⟩ := data.bytes 3 (by decide)
    obtain ⟨x0,h0⟩ := data.bytes 0 (by decide)
    obtain ⟨x5,h5⟩ := data.bytes 5 (by decide)
    obtain ⟨x6,h6⟩ := data.bytes 6 (by decide)
    obtain ⟨x7,h7⟩ := data.bytes 7 (by decide)
    obtain ⟨x4,h4⟩ := data.bytes 4 (by decide)
    let s1 := r.set 11 (byteValue false x1)
    let s2 := s1.set 12 (byteValue false x2)
    let s3 := s2.set 13 (byteValue false x3)
    let s4 := s3.set 14 (byteValue false x0)
    let s5 := s4.set 15 (byteValue false x5)
    let s6 := s5.set 16 (byteValue false x6)
    let s7 := s6.set 17 (byteValue false x7)
    let s8 := s7.set 10 (byteValue false x4)
    have live : Live s8 i :=
      ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
    obtain ⟨run,post⟩ := finish (n := 8) (by decide) live b.ram m link
    refine ⟨_,?_,post⟩
    erw [entry,
      readByte (r := r) nodeUsize_at30 0 (readPC 8) 11 arg h1,
      readByte (r := s1) nodeUsize_at30 1 (readPC 8+4) 12 arg h2,
      readByte (r := s2) nodeUsize_at30 2 (readPC 8+8) 13 arg h3,
      readByte (r := s3) nodeUsize_at30 3 (readPC 8+12) 14 arg h0,
      readByte (r := s4) nodeUsize_at30 4 (readPC 8+16) 15 arg h5,
      readByte (r := s5) nodeUsize_at30 5 (readPC 8+20) 16 arg h6,
      readByte (r := s6) nodeUsize_at30 6 (readPC 8+24) 17 arg h7,
      readByte (r := s7) nodeUsize_at30 7 (readPC 8+28) 10 arg h4]
    exact run

theorem accept (h : Live r i) (bank : RamBank) (m : Memory) (ok : r.get 10 = 1) :
    ∃ q, program.run bank ret ⟨r,m⟩ 3 = some (KA.fdtChild,⟨q,m⟩) ∧
      Live q (i+1) ∧ q.get 1 = backPC ∧ q.get 10 = sp+0xe0 ∧ q.get 11 = Buffer.dst := by
  have eq : program.step bank ret ⟨r.set 10 1,m⟩ =
      some (tallyPC,⟨(r.set 10 1).set 11 1,m⟩) := by kernel_rfl
  rw [set_known _ _ _ ok] at eq
  have live : Live (r.set 11 1) i :=
    ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  obtain ⟨run,post⟩ := accepted live bank m
  exact ⟨_,first eq run,post,rfl,rfl,rfl⟩

theorem run {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Data b m a n) :
    ∃ q, program.run b.ram startPC ⟨r,m⟩ (2 + (checks n + 4)) = some (KA.fdtChild,⟨q,m⟩) ∧
      Live q (i+1) ∧ q.get 1 = backPC ∧ q.get 10 = sp+0xe0 ∧ q.get 11 = Buffer.dst := by
  obtain ⟨s,one,h₁,link,arg⟩ := call p h data
  obtain ⟨two,h₂,saved,input⟩ := size p h₁ data arg
  obtain ⟨u,three,h₃,ok⟩ := read h₂ data (saved.trans link) input
  obtain ⟨q,four,post⟩ := accept h₃ b.ram m ok
  exact ⟨q,transfer one (transfer two (first three four)),post⟩

end M0.Runtime.Allocation.Processors.Cell
