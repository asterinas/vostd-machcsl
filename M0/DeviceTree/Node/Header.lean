import M0.DeviceTree.Node.Property
import M0.DeviceTree.Node.PropertyName

/-! A root beginning with a property can always enter the two-word
property header reader. The bounds come from device-tree discovery. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def header := rv_pc% KA.nodeProperty [25]

def active (r : RegMap) (p n : PAddr) := classified r p n 3

theorem findLayout : Layout 0xc80 0xd60 0xe50 := by
  constructor <;> decide +kernel

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem decode (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) (f : RegFile) :
    ∃ r st m,
      let p := Find.ptr pa dt
      let n := Find.length pa dt
      let z := active r p n
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) 69 =
        some (header, frame (fullRegs (arguments z) (p+8) (n-8)) (stack (arguments z) st 0xc80) (blob pa dt :: m)) ∧
      Cursor r p n ∧ View st p n ∧ Published pa dt m := by
  have noNop : NoRootNop dt := by change rootTag dt ≠ 4; omega
  obtain ⟨r, st, m, actual⟩ := classifyRoot i k ok key mapped hn noNop f
  dsimp only at actual
  rw [hp] at actual
  obtain ⟨boot, cur, v, _, pub⟩ := actual
  let p := Find.ptr pa dt
  let n := Find.length pa dt
  let z := active r p n
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have l : 12 ≤ (n-8).toNat := by
    have full := ((firstChild i hn).prop hp).1
    have eq : n.toNat = Fdt.word dt 36 := Find.length_eq pa dt
    rw [BitVec.toNat_sub]
    change 12 ≤ (2^64 - 8 + n.toNat)%(2^64)
    omega
  have ptr : read (stack (arguments z) st 0xc80) 0xe50 8 = p+8 := by
    simp (disch := decide +kernel) only [stack, read_away]
    exact v.slice
  have tag : Tag c.bank (stack (arguments z) st 0xc80) (blob pa dt :: m) (p+8) 3 := by
    rw [← hp]
    exact (firstTag i (bounds i ok).2 mapped hn noNop (stack (arguments z) st 0xc80) m).1
  have a := call c (r := z) st (blob pa dt :: m) cur.sp cur.slice
  have b := save c.window (r := arguments z) (blob pa dt :: m) findLayout cur.sp rfl v.len (Nat.le_trans (by decide : 4 ≤ 12) l)
  have d := checkTag c.window (arguments z) findLayout rfl (n-8) ptr tag
  have e := headerSize c.window (arguments z) (stack (arguments z) st 0xc80) (blob pa dt :: m) (p+8) (n-8) l
  exact ⟨r, st, m, Program.chain boot (Program.chain (Program.chain a b) (Program.chain d e)), cur, v, pub⟩

theorem firstHeader (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) :
    ∃ r st m,
      let p := Find.ptr pa dt
      let n := Find.length pa dt
      let z := active r p n
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) 69 =
        some (header, frame (fullRegs (arguments z) (p+8) (n-8)) (stack (arguments z) st 0xc80) (blob pa dt :: m)) ∧
      Cursor r p n ∧ View st p n ∧ Published pa dt m :=
  decode i k (i.tailFits linked.tailLayout fits space) linked.key mapped hn hp (i.handoffFile k)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootHeader (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (hp : rootTag dt = 3) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img header 69) := by
  obtain ⟨_, _, _, h, _⟩ := firstHeader i k linked fits space mapped hn hp
  exact i.bootSegment k a args linked fits space h

end M0.Runtime.Node.Property
