import M0.Certificates.Checks.Run

/-! Checked read footprints for the nested QEMU CPU topology.
The iterator consumes a cluster of cores with one cpu property each.
It skips the phandle value. The separate resource parser still checks
the enabled CPU list independently of this subtree. -/
namespace M0.Runtime.Reloc.Pattern.Topology
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

private def octet (i : Nat) (op : Load) (x : Arg) : Probe :=
  ⟨.ptr ⟨.body,Ascii.idx i⟩,op,x⟩

private def byte (i n : Nat) := octet i .lbu (.literal (Ascii.idx n))

private def token (i n : Nat) : List Probe :=
  [byte i 0,byte (i+1) 0,byte (i+2) 0,octet (i+3) .lb (.literal (Ascii.idx n))]

private def letter (i : Nat) (x : Arg) : List Probe := [octet i .lbu x,octet i .lb x]

private def text (i : Nat) : List Nat → List Probe
  | [] => []
  | c::cs => letter i (.literal (Ascii.idx c)) ++ text (i+1) cs

private def root : List Probe :=
  token 0 1 ++ text 4 [99,112,117,45,109,97,112] ++ [byte 11 0] ++
  token 12 1 ++ text 16 [99,108,117,115,116,101,114,48] ++ [byte 24 0]

private def suffixBytes (i : Nat) (form : Form) : List Probe :=
  letter i (.lit ⟨.digit,1⟩) ++ match form with
    | .one => [byte (i+1) 0]
    | .two => letter (i+1) (.lit ⟨.second,1⟩) ++ [byte (i+2) 0]
    | .three => letter (i+1) (.lit ⟨.second,1⟩) ++ letter (i+2) (.lit ⟨.third,1⟩) ++ [byte (i+3) 0]

/-- BEGIN_NODE, core name, four-byte cpu property at string offset 263,
and END_NODE. The next core starts 32 bytes later. -/
private def coreReads (i : Nat) (form : Form) : List Probe :=
  token i 1 ++ text (i+4) [99,111,114,101] ++ suffixBytes (i+8) form ++
  token (i+12) 3 ++ token (i+16) 4 ++
  [byte (i+20) 0,byte (i+21) 0,byte (i+22) 1,octet (i+23) .lb (.literal 7)] ++ token (i+28) 2

private def descriptors : List Probe :=
  [⟨.literal KA.deviceTree,.ld,.ptr (Word.val 0)⟩,
   ⟨.literal (KA.deviceTree+8),.ld,.lit ⟨.fileSize,438⟩⟩,
   ⟨.literal (KA.deviceTree+28),.lwu,.lit ⟨.names,4⟩⟩,
   ⟨.literal (KA.deviceTree+48),.lwu,.lit ⟨.stringBytes,434⟩⟩]

private def names : List Probe :=
  [⟨.ptr ⟨.names,267⟩,.lbu,.literal 99⟩, ⟨.ptr ⟨.names,267⟩,.lb,.literal 99⟩,
   ⟨.ptr ⟨.names,268⟩,.lbu,.literal 112⟩, ⟨.ptr ⟨.names,268⟩,.lb,.literal 112⟩,
   ⟨.ptr ⟨.names,269⟩,.lbu,.literal 117⟩, ⟨.ptr ⟨.names,269⟩,.lb,.literal 117⟩,
   ⟨.ptr ⟨.names,270⟩,.lbu,.literal 0⟩]

/-- The index must match Probe.lookup. Missing entries cause that
operation to fail and cannot create an unchecked read. -/
private def buckets (xs : List Probe) : List (List Probe) :=
  (List.range 4).map fun i => xs.filter fun q =>
    match q.addr with
    | .ptr w => w.low.toNat / 16 == i
    | _ => false

def reads (first : Bool) (form : Form) : Footprint :=
  let xs := if first then root ++ coreReads 28 form else coreReads 12 form
  ⟨Probe.index, [descriptors] ++ buckets xs ++ List.replicate 12 [] ++ [names]⟩

def closeReads : Footprint :=
  ⟨Probe.index, [[]] ++ buckets (token 12 2 ++ token 16 2)⟩

def blocks (form : Form) : Nat :=
  match form with | .one => 85 | .two => 89 | .three => 93

def width (first : Bool) : Nat := if first then 60 else 32

def cost (first : Bool) (form : Form) := (if first then 177 else 0) + blocks form

end M0.Runtime.Reloc.Pattern.Topology
