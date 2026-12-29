import M0.Runtime.Allocation.StringFrame

/-! One iteration of the linked string conversion. It walks backwards
over zero bytes and returns when the first nonzero byte is found. -/

namespace M0.Runtime.Allocation.Processors.AsStr
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

def readPC := rv_pc% KA.nodeString [21]

def tailRegs (r : RegMap) (p : PAddr) (n : Nat) :=
  (r.set 11 (idx (n+1))).set 14 (atByte p (n+1))

def checked (r : RegMap) (p : PAddr) (n : Nat) (x : BitVec 8) :=
  (tailRegs r p n).set 13 (x.signExtend 64)

def shorter (r : RegMap) (p : PAddr) (n : Nat) (x : BitVec 8) :=
  ((checked r p n x).set 14 (atByte p n)).set 14 (idx n)

variable {r : RegMap} {st : Bytes} {m : Memory} {p : PAddr} {off prop n : Nat}

variable {bank : RamBank} {x : BitVec 8}

theorem dec (p : PAddr) (n : Nat) : atByte p (n+1) + (-1) = atByte p n := by
  unfold atByte Ascii.atByte Ascii.idx
  rw [BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.sub_eq_add_neg]
  exact BitVec.add_sub_cancel _ _

theorem test (st : Bytes) (m : Memory) (bank : RamBank)
    (len : r.get 14 = idx (n+1)) (small : n+1 < 2^64) :
    program.run bank checkPC (frame r st m) 1 = some (readPC,frame r st m) := by
  have cond : bcond .BEQ (r.get 14) (r.get 0) = false := by
    rw [len]
    change (idx (n+1) == 0#64) = false
    apply beq_eq_false_iff_ne.mpr
    intro he
    have bad := congrArg BitVec.toNat he
    rw [idx,Ascii.idx,BitVec.toNat_ofNat,BitVec.toNat_zero,Nat.mod_eq_of_lt small] at bad
    omega
  rw [one Blocks.nodeString_at20]
  simp only [sites,Blocks.nodeString_at20,basic,Option.getD_some]
  rw [Node.branch .BEQ 14 0 0x74 false readPC cond]
  rfl

theorem exhausted (st : Bytes) (m : Memory) (bank : RamBank)
    (len : r.get 14 = idx 0) :
    program.run bank checkPC (frame r st m) 1 = some (returnPC true,frame r st m) := by
  rw [one Blocks.nodeString_at20]
  simp only [sites,Blocks.nodeString_at20,basic,Option.getD_some]
  rw [Node.branch .BEQ 14 0 0x74 true (returnPC true) (by rw [len]; rfl)]
  rfl

theorem byte (ptr : r.get 10 = p) (len : r.get 14 = idx (n+1))
    (data : ByteAt bank st m (atByte p n) x) (ascii : x.toNat < 128) :
    program.run bank readPC (frame r st m) 1 = some (trimPC,frame (checked r p n x) st m) := by
  have addr : effective (tailRegs r p n) 14 0xfff = atByte p n := dec p n
  have cond : bcond .BGE ((checked r p n x).get 13) ((checked r p n x).get 0) = true := by
    change (!(x.signExtend 64).slt 0) = true
    rw [Ascii.nonnegative ascii]
    rfl
  rw [one Blocks.nodeString_at21]
  simp only [sites,Blocks.nodeString_at21,basic,Option.getD_some]
  rw [core (rv_pc% KA.nodeString [22]) 11 (applyWord (· + ·) 0#64 (r.get 14)),
      core (rv_pc% KA.nodeString [23]) 14 (applyWord (· + ·) (r.get 14) (r.get 10)),
      applyWord_eq,BitVec.zero_add,applyWord_eq,len,ptr,BitVec.add_comm (idx (n+1)) p]
  change Early.run _ (frame (tailRegs r p n) st m) _ _ = _
  rw [byteLoad true 13 14 0xfff (rv_pc% KA.nodeString [24]) data addr]
  change Early.run _ (frame (checked r p n x) st m) _ _ = _
  rw [Node.branch .BGE 13 0 0x1ff0 true trimPC cond]
  rfl

theorem trim (ptr : r.get 10 = p) (m : Memory) (st : Bytes) (bank : RamBank)
    (k : Bool) (cond : bcond .BNE (x.signExtend 64) 0 = k) :
    program.run bank trimPC (frame (checked r p n x) st m) 1 =
      some (if k then popPC else checkPC,frame (shorter r p n x) st m) := by
  have shorterLen : atByte p n - r.get 10 = idx n := by
    rw [ptr,atByte,Ascii.atByte,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [one Blocks.nodeString_at17]
  simp only [sites,Blocks.nodeString_at17,basic,Option.getD_some]
  rw [core (rv_pc% KA.nodeString [18]) 14 (applyWord (· + ·) (atByte p (n+1)) (-1)),
      applyWord_eq,dec,core (rv_pc% KA.nodeString [19]) 14 (applyWord (· - ·) (atByte p n) (r.get 10)),
      applyWord_eq,shorterLen]
  change Early.run _ (frame (shorter r p n x) st m) _ _ = _
  cases k
  · rw [Node.branch .BNE 13 0 0x1fec false checkPC (by exact cond)]
    rfl
  rw [Node.branch .BNE 13 0 0x1fec true popPC (by exact cond)]
  rfl

end M0.Runtime.Allocation.Processors.AsStr
