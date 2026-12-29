import M0.Code.Advance
import M0.Runtime.Geometry.ParserInput

/-! The reservation map starts with a pointer, length and a one-byte flag.
The caller copies the flag as a whole doubleword, then masks off all but
its low bit. The seven bytes above it may have any values. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Reserve
open Geometry Geometry.Conditions M0.Regions M0.Rust.PostFdt View Allocation

def pc := rv_next% entry [150]
def initial := (18,KA.deviceTree) :: CollectStart.initial
def out := phys (frameSP+0x3040)
def iter := Decode.pos
def desc (z : Bytes) : Span := ⟨globalPA,56,z⟩
def work (x y : Bytes) (z : Bytes) : Memory :=
  [⟨iter,24,x⟩,⟨out,24,y⟩,desc z]

def sites : List Site :=
  (rv_sites% KA.snapshot [KA.reservations,(rv_pc% KA.reservations [11])]) ++
  (rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [141]),(rv_pc% KA.parse_memory_regions [150])])

theorem flat : program.flatten [KA.reservations,(rv_pc% KA.reservations [4]),(rv_next% entry [141]),(rv_next% entry [148])] =
    some sites := by kernel_rfl

def header (z : Bytes) := Load.lwu.extend ((desc z).read (physical (KA.deviceTree+32)) 4)
def addr (z : Bytes) := (desc z).read (physical (KA.deviceTree+0)) 8
def len (z : Bytes) := (desc z).read (physical (KA.deviceTree+8)) 8

def first (y : Bytes) (a n : Addr) : Span :=
  let d := Span.mk out 24 y
  let d := d.set (physical (frameSP+0x3040+0)) 8 (some a)
  let d := d.set (physical (frameSP+0x3040+8)) 8 (some n)
  d.set (physical (frameSP+0x3040+16)) 1 (some 0)

def copy (x : Bytes) (d : Span) : Span :=
  let f := Span.mk iter 24 x
  let f := f.set (physical (frameSP+0x3020+0xc8)) 8 (some (d.read (physical (frameSP+0x3020+0x20)) 8))
  let f := f.set (physical (frameSP+0x3020+0xd0)) 8 (some (d.read (physical (frameSP+0x3020+0x28)) 8))
  f.set (physical (frameSP+0x3020+0xd8)) 8 (some (d.read (physical (frameSP+0x3020+0x30)) 8))

def completed (w : Memory) (s : State) : Prop :=
  if Reserved.known s.regs initial then s.mem = w else False

def branch (a : Addr) :=
  a == (rv_pc% KA.reservations [3]) || a == (rv_next% entry [147]) || a == (rv_next% entry [149])

def mid (y z : Bytes) :=
  first y (applyWord (· + ·) (addr z) (header z)) (applyWord (· - ·) (len z) (header z))

private theorem computed (r : RegMap) (x y z : Bytes) (w : Memory) :
    obligations branch pc (completed w) KA.reservations
      ⟨Reserved.update r DecodeStore.final,work x y z⟩ sites =
    (bcond .BLTU (len z) (header z) = false ∧
     bcond .BEQ ((mid y z).read (physical (frameSP+0x3020+0x28)) 8) 0 = false ∧
     bcond .BNE (applyWord (· &&& ·) ((mid y z).read (physical (frameSP+0x3020+0x30)) 8) 1)
       0 = false ∧
     [copy x (mid y z),mid y z,desc z] = w) := by
  kernel_rfl

def flag (y : Bytes) : Addr := read (write y 16 1 0) 16 8

theorem mask (y : Bytes) : flag y &&& 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have low := congrArg (fun x => x.getLsbD 0) (nth_read (write y 16 1 0) 16 8 0 (by decide))
  simp [nthByte,write] at low
  by_cases h : j = 0
  · subst j
    simpa [flag] using low
  simp [BitVec.getLsbD_and,BitVec.getLsbD_one,h]

def off (dt : File) : Addr := (Rust.Fdt.word (Dtb.byte dt) 4).setWidth 64
def left (dt : File) : Addr := BitVec.ofNat 64 dt.size - off dt

theorem fields {machine : MachineConfig} {pa : PAddr} {dt : File} {fw : Nat}
    (i : Input machine dt pa fw) :
    addr (Find.raw pa dt) = Rust.linearVA pa ∧ len (Find.raw pa dt) = BitVec.ofNat 64 dt.size ∧
    header (Find.raw pa dt) = off dt := by
  have a := Find.load64 pa dt 1
  change read (Find.raw pa dt) 8 8 = (Rust.Fdt.word (Dtb.byte dt) 1).setWidth 64 at a
  rw [← i.header.2,BitVec.ofNat_toNat]
  simp only [addr,len,header,Span.read,Span.offset,desc,
    show (physical (KA.deviceTree+0)).toNat - globalPA.toNat = 0 by decide +kernel,
    show (physical (KA.deviceTree+8)).toNat - globalPA.toNat = 8 by decide +kernel,
    show (physical (KA.deviceTree+32)).toNat - globalPA.toNat = 32 by decide +kernel]
  refine ⟨Find.base_eq pa dt,a,?_⟩
  change (read (Find.raw pa dt) 32 4).setWidth 64 = _
  apply congrArg (BitVec.setWidth 64)
  apply bv_eq_of_bytes (n := 4)
  intro j hj
  rw [nth_read _ _ _ _ hj,Find.raw,show (32+j)/8 = 4 by omega,show (32+j)%8 = j by omega]
  change nthByte (n := 8) (Rust.Fdt.word (Dtb.byte dt) 5 ++ Rust.Fdt.word (Dtb.byte dt) 4) j = _
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [nthByte,BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.getLsbD_append, ite_eq_left (show 8*j+b < 32 by omega)]

theorem values (y : Bytes) (a n : Addr) :
    (first y a n).read (physical (frameSP+0x3020+0x20)) 8 = a ∧
    (first y a n).read (physical (frameSP+0x3020+0x28)) 8 = n ∧
    (first y a n).read (physical (frameSP+0x3020+0x30)) 8 = flag y := by
  simp only [first,Span.read,Span.set,Span.offset,
    show (physical (frameSP+0x3040+0)).toNat - out.toNat = 0 by decide +kernel,
    show (physical (frameSP+0x3040+8)).toNat - out.toNat = 8 by decide +kernel,
    show (physical (frameSP+0x3040+16)).toNat - out.toNat = 16 by decide +kernel,
    show (physical (frameSP+0x3020+0x20)).toNat - out.toNat = 0 by decide +kernel,
    show (physical (frameSP+0x3020+0x28)).toNat - out.toNat = 8 by decide +kernel,
    show (physical (frameSP+0x3020+0x30)).toNat - out.toNat = 16 by decide +kernel]
  exact ⟨Eq.trans (by kernel_rfl) (pack_eq a),Eq.trans (by kernel_rfl) (pack_eq n),by kernel_rfl⟩

theorem copied (x y : Bytes) (a n : Addr) :
    read (copy x (first y a n)).bytes 0 8 = a ∧ read (copy x (first y a n)).bytes 8 8 = n := by
  obtain ⟨ha,hn,hf⟩ := values y a n
  simp only [copy,ha,hn,hf,Span.set,Span.offset,
    show (physical (frameSP+0x3020+0xc8)).toNat - iter.toNat = 0 by decide +kernel,
    show (physical (frameSP+0x3020+0xd0)).toNat - iter.toNat = 8 by decide +kernel,
    show (physical (frameSP+0x3020+0xd8)).toNat - iter.toNat = 16 by decide +kernel]
  constructor
  · apply Eq.trans _ (pack_eq a); kernel_rfl
  apply Eq.trans _ (pack_eq n); kernel_rfl

theorem beginMap {machine : MachineConfig} {pa : PAddr} {dt : File} {fw : Nat}
    (i : Input machine dt pa fw) (r : RegMap) (x y : Bytes)
    (args : Reserved.known r DecodeStore.final = true) (bound : (off dt).toNat < dt.size) :
    let z := Find.raw pa dt
    let d := first y (Rust.linearVA pa + off dt) (left dt)
    ∃ t, Early.run KA.reservations ⟨r,work x y z⟩ sites = some (pc,t) ∧
      Reserved.known t.regs initial = true ∧ bootGP r = bootGP t.regs ∧
      t.mem = [copy x d,d,desc z] := by
  intro z d
  have test := computed r x y z [copy x d,d,desc z]
  obtain ⟨ha,hn,hh⟩ := fields i
  have eq : mid y z = d := by
    dsimp only [mid,z,d]
    rw [ha,hn,hh,applyWord_eq,applyWord_eq]
    rfl
  have lenEq : (BitVec.ofNat 64 dt.size).toNat = dt.size := by
    rw [← i.header.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have nz : bcond .BEQ (left dt) 0 = false := by
    simp only [bcond,beq_eq_false_iff_ne,left]
    intro h
    have h' := congrArg BitVec.toNat h
    have le : off dt ≤ BitVec.ofNat 64 dt.size := by
      change (off dt).toNat ≤ (BitVec.ofNat 64 dt.size).toNat
      omega
    rw [BitVec.toNat_sub_of_le le,lenEq] at h'
    change dt.size - (off dt).toNat = 0 at h'
    omega
  have lt : bcond .BLTU (BitVec.ofNat 64 dt.size) (off dt) = false := by
    simp only [bcond,BitVec.ult,lenEq,decide_eq_false_iff_not]
    omega
  obtain ⟨_,size,pad⟩ := values y (Rust.linearVA pa + off dt) (left dt)
  rw [Reserved.update_eq _ _ args,eq] at test
  unfold z d at test
  rw [hn,hh,lt,size,pad,nz,applyWord_eq,mask] at test
  obtain ⟨u,exec,post⟩ := Conditions.sound (Eq.mpr test ⟨rfl,rfl,by decide,rfl⟩)
  have gp := Early.run_preserves (k := 3) (by decide +kernel) exec
  unfold completed at post
  split at post
  · exact ⟨u,exec,by assumption,by unfold bootGP; rw [gp],post⟩
  contradiction

end Reserve

end M0.Runtime.Reloc
