import M0.Certificates.Family.Queries.SkipFeature.Parse
import M0.Certificates.Family.Queries.FindNext.Ordinary.Compare
import M0.Certificates.Family.Queries.FindNext.Ordinary.Spill

/-! The loop in Cpu::property has one cursor, a borrowed key from
the read-only image, and a 32-byte NodeProperty result. At each iteration
the next tag decides whether the caller should parse, skip a NOP, or
return None. Values of the properties are never compared. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

def headPC := rv_pc% KA.cpuProperty [37]
def tagPC := rv_pc% KA.cpuProperty [41]
def parsePC := rv_pc% KA.cpuProperty [60]
def returnPC := rv_pc% KA.cpuProperty [65]
def nextPC := rv_pc% KA.cpuProperty [76]
def nonePC := rv_pc% KA.cpuProperty [81]
def somePC := rv_pc% KA.cpuProperty [94]

/-- The search does not need a concrete output pointer or the values
of the enclosing ISA loop's callee saves. -/
structure Frame where
  top : Nat
  path : PAddr
  width : PAddr
  original : Regs

def Frame.reader (f : Frame) : Reader := ⟨f.top,f.top+80,returnPC⟩
def Frame.sp (f : Frame) := f.reader.stack
def Frame.out (f : Frame) := Stack.addr (f.top+80)
abbrev Frame.region (f : Frame) := f.reader.region
abbrev Frame.data (f : Frame) := f.region.data

def Frame.valid (f : Frame) (mask : Mask) : Prop :=
  f.reader.space ∧ f.out = f.sp+80 ∧ offset (f.sp+32) = f.top+32 ∧
  offset (f.sp+72) = f.top+72 ∧
  f.original.get 21 = .lit 4 ∧ f.original.get 22 = .lit 0x4000000 ∧
  f.original.get 23 = .lit 7 ∧ f.original.get 24 = .lit 0x3000000 ∧
  f.path.toNat+f.width.toNat ≤ 2^64 ∧
  ByteScan.Storage.image.check mask f.path.toNat f.width.toNat = true

/-- Only the image validity branch of Storage.valid is used for the
query key. The DTB key is separately covered by Record.span. -/
instance (f : Frame) (mask : Mask) : Decidable (f.valid mask) := by
  unfold Frame.valid
  infer_instance

structure Live (f : Frame) (s : Model) : Prop where
  stack : s.regs.get 2 = .lit f.sp
  dst : s.regs.get 8 = f.original.get 8
  width : s.regs.get 9 = .lit f.width
  path : s.regs.get 18 = .lit f.path
  high : High f.original s.regs

/-- The first cell covering the iterator flag is its own byte store. -/
def clearAt (i : Nat) : Cells → Bool
  | [] => false
  | x::xs =>
    if x.pos ≤ i ∧ i < x.pos+x.width then
      x.pos == i && x.width == 1 && x.value == .lit 0
    else clearAt i xs

structure Saved (f : Frame) (cs : Cells) : Prop where
  tree : Slot cs (f.sp+32) (.lit KA.deviceTree)
  legalFlag : legal (f.sp+72) 1 Stack.localBank = true
  flagStack : inStack (f.sp+72) 1 = true
  clear : clearAt (offset (f.sp+72)) cs = true

structure Input (f : Frame) (s : Model) (j len : Nat) : Prop extends Live f s where
  saved : Saved f s.cells
  pos : Position s.cells f.sp j len

structure Ready (f : Frame) (s : Model) (j len : Nat) : Prop extends Input f s j len where
  avail : s.regs.get 10 = .lit (addr len)

structure Found (f : Frame) (s : Model) (dt : File) (j : Nat) : Prop where
  name : s.regs.get 19 = .ptr (addr (SkipProperty.start dt j))
  value : Slot s.cells (f.out+16) (.ptr (addr (j+12)))
  size : Slot s.cells (f.out+24) (.lit (addr (SkipProperty.size dt j)))

def resultPC : Option Nat → PAddr
  | some _ => somePC
  | none => nonePC

def Result (f : Frame) (s : Model) (dt : File) (q : Option Nat) : Prop :=
  Live f s ∧ ∀ j, q = some j → Found f s dt j

def keyAt (dt : File) (j : Nat) : ByteCompare.Input := ⟨.tree,SkipProperty.start dt j⟩
def Frame.label (f : Frame) : ByteCompare.Input := ⟨.image,f.path.toNat⟩
def delta (f : Frame) (d : Data) (dt : File) (j : Nat) :=
  FindNext.Ordinary.response (ByteCompare.search d (keyAt dt j) f.label f.width.toNat)

def matchesKey (f : Frame) (d : Data) (dt : File) (j len : Nat) :=
  addr len == f.width && Allocation.Processors.Compare.narrowed (delta f d dt j) == 0

/-- A search stops at the first equal name or at the end of the
property list. The count tracks parsed records, including mismatches. -/
inductive Search (f : Frame) (d : Data) (dt : File) (mask : Mask) (limit : Nat) :
    Nat → Nat → Option Nat → Prop where
  | absent {j t} (room : j+4 ≤ limit) (endTag : t = 1 ∨ t = 2)
      (word : Word dt mask j t) : Search f d dt mask limit j 0 none
  | pad {j n q} (word : Word dt mask j 4) (tail : Search f d dt mask limit (j+4) n q) :
      Search f d dt mask limit j n q
  | found {j stop key} (record : SkipProperty.Record dt mask limit j stop key)
      (hit : matchesKey f d dt j key.length = true) : Search f d dt mask limit j 1 (some j)
  | more {j stop key n q} (record : SkipProperty.Record dt mask limit j stop key)
      (miss : matchesKey f d dt j key.length = false) (tail : Search f d dt mask limit stop n q) :
      Search f d dt mask limit j (n+1) q

theorem Search.room {f : Frame} {d : Data} {dt : File} {mask : Mask} {limit j n : Nat}
    {q : Option Nat} (h : Search f d dt mask limit j n q) : j+4 ≤ limit := by
  induction h with
  | absent room _ _ => exact room
  | pad _ _ ih => omega
  | found record _ | more record _ _ _ =>
    have enough := record.payload
    unfold SkipProperty.used at enough
    omega

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
