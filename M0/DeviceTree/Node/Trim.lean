import M0.DeviceTree.Node.Root

/-! Advance the live structure slice past FDT_BEGIN_NODE and read the
first byte of the root's name. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay

set_option maxHeartbeats 380000
set_option maxRecDepth 65536

def saved (r : RegMap) :=
  ((((r.set 2 (KA.sp - 0x3340)).set 9 (KA.sp - 0x31b0)).set 10 Find.keyVA).set 11 0).set 18 KA.deviceTree

theorem saved_eq {r : RegMap} (hr : Split r) : saved r = r := by
  simp only [saved, set_known r _ _ hr.sp, set_known r _ _ hr.slice,
    set_known r _ _ hr.first, set_known r _ _ hr.len, set_known r _ _ hr.tree]

def beforeTrim (r : RegMap) (p n : PAddr) :=
  let r := (tokenRegs r p n).set 12 0x1000000
  (r.set 13 (p + 4)).set 26 n

def trimRegs (r : RegMap) (p n : PAddr) :=
  let r := beforeTrim r p n
  (r.set 26 (n + (-4))).set 12 (n + (-4))

def trimStack (st : Bytes) (p n : PAddr) :=
  let st := write st 0xcf0 8 n
  write (write st 0xe50 8 (p + 4)) 0xe58 8 (n + (-4))

theorem trim (c : Context) {r : RegMap} (st : Bytes) (m : Memory)
    (hr : Split r) (p n : PAddr) (hn : 8 ≤ n.toNat) :
    program.run c.bank (KA.nodeFind + 0xba)
      (frame ((tokenRegs r p n).set 12 0x1000000) st m) 1 =
    some (KA.nodeFind + 0xd4, frame (trimRegs r p n) (trimStack st p n) m) := by
  have asp : effective (beforeTrim r p n) 2 0x30 = KA.sp - 0x3310 := by
    change r.get 2 + BitVec.signExtend 64 (0x30#12) = _
    rw [hr.sp]
    decide +kernel
  have a0 : effective (trimRegs r p n) 9 0 = KA.sp - 0x31b0 := by
    change r.get 9 + BitVec.signExtend 64 (0#12) = _
    rw [hr.slice]
    decide +kernel
  have a8 : effective (trimRegs r p n) 9 8 = KA.sp - 0x31a8 := by
    change r.get 9 + BitVec.signExtend 64 (8#12) = _
    rw [hr.slice]
    decide +kernel
  rw [one Blocks.b532]
  simp only [sites, Blocks.b532, basic, Option.getD_some]
  rw [core (KA.nodeFind + 0xbe) 13 (applyWord (· + ·) p 4),
    core (KA.nodeFind + 0xc2) 26 (applyWord (· - ·) n 0),
    show applyWord (· - ·) n 0 = n by simp [applyWord_eq], applyWord_eq]
  change Early.run _ (frame (beforeTrim r p n) st m) _ _ = _
  rw [stackStore c .sd 2 26 0x30 (KA.sp - 0x3310) (KA.nodeFind + 0xc4) 0xcf0 asp,
    core (KA.nodeFind + 0xc6) 26 (applyWord (· + ·) n (-4)),
    core (KA.nodeFind + 0xca) 12 (applyWord (· + ·) n (-4)), applyWord_eq]
  change Early.run _ (frame (trimRegs r p n) _ m) _ _ = _
  rw [stackStore c .sd 9 13 0 (KA.sp - 0x31b0) (KA.nodeFind + 0xcc) 0xe50 a0,
    stackStore c .sd 9 26 8 (KA.sp - 0x31a8) (KA.nodeFind + 0xd0) 0xe58 a8]
  have neq : n + (-4) ≠ 0 := by
    intro h
    have he := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_neg] at he
    change (n.toNat + (2^64 - 4) % (2^64)) % (2^64) = 0 at he
    omega
  have cond : bcond .BEQ (n + (-4)) 0 = false := by rw [bcond, beq_eq_false_iff_ne]; exact neq
  change Early.run (KA.nodeFind + 0xd0)
    (frame (trimRegs r p n) (trimStack st p n) m) _ c.bank = _
  rw [branch (r := trimRegs r p n) .BEQ 12 25 0x1c false (KA.nodeFind + 0xd4) cond]
  rfl

def nameRegs (r : RegMap) (p n : PAddr) :=
  let r := (trimRegs r p n).set 12 0
  (r.set 14 (p+4)).set 15 0

theorem rootName (c : Context) {r : RegMap} {st : Bytes} {m : Memory}
    (p n : PAddr) (h : ByteAt c.bank st m (p + 4) 0) :
    program.run c.bank (KA.nodeFind + 0xd4) (frame (trimRegs r p n) st m) 2 =
      some (KA.nodeFind + 0x116, frame (nameRegs r p n) st m) := by
  have start :
      program.run c.bank (KA.nodeFind + 0xd4) (frame (trimRegs r p n) st m) 1 =
      some (KA.nodeFind + 0xd8, frame (((trimRegs r p n).set 12 0).set 14 (p+4)) st m) := by
    rw [one Blocks.b533]
    simp only [sites, Blocks.b533, basic, Option.getD_some]
    rw [core (KA.nodeFind + 0xd6) 12 0, core (KA.nodeFind + 0xd8) 14 (applyWord (· + ·) 0 (p+4)),
      applyWord_eq]
    simp [Early.run]
  refine Program.chain (n := 1) start ?_
  rw [one Blocks.b534]
  simp only [sites, Blocks.b534, basic, Option.getD_some]
  have he : effective (((trimRegs r p n).set 12 0).set 14 (p+4)) 14 0 = p+4 := by
    change p+4 + BitVec.signExtend 64 (0#12) = _
    simp
  rw [byteLoad false 15 14 0 (KA.nodeFind + 0xdc) h he]
  rfl

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem openRoot (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (f : RegFile) :
    ∃ r st m,
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) 25 =
        some (KA.nodeFind + 0x116,
          frame (nameRegs (saved r) (Find.ptr pa dt) (Find.length pa dt)) st (blob pa dt :: m)) ∧
       Slash st ∧ r.get 8 = rootOut ∧ PublishedFrom pa dt m img := by
  obtain ⟨r, st, m, hr, split, slash, out, pub⟩ := firstDispatch i k ok key mapped hn f
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have full : 8 ≤ (Find.length pa dt).toNat := by
    rw [Find.length_eq]
    exact (firstToken i).1
  have tr := trim c st (blob pa dt :: m) split (Find.ptr pa dt) _ full
  have first := atStructure i (bounds i ok).2 mapped
    (trimStack st (Find.ptr pa dt) (Find.length pa dt)) m 4
    (Nat.lt_of_lt_of_le (by decide : 4 < 8) (firstToken i).1)
  rw [Dtb.byte, emptyRootName i hn] at first
  have name := rootName (r := r) c (Find.ptr pa dt) (Find.length pa dt) first
  refine ⟨r, trimStack st (Find.ptr pa dt) (Find.length pa dt), m, ?_, slash, out, pub⟩
  rw [saved_eq split]
  exact Program.chain (Program.chain hr tr) name

end M0.Runtime.Node
