import M0.Certificates.Family.Queries.SkipEnter.Properties.Spec
import M0.Certificates.Family.Queries.SkipReturn.NameSize
import M0.Certificates.Family.Queries.SkipEnter.Validate.Spec
import M0.Certificates.Family.Queries.Property.Name

/-! Stack and stream preconditions for the linked NodeProperty::parse call. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipProperty
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Frame Writable storeStep saved)
open SkipReturn (Slot assign)
open SkipEnter (Position)
open SkipEnter.Properties (Input Live Protected resume Parse)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {cs xs ys zs : Cells} {sp cur a : PAddr} {r : Regs}
  {j k len stop limit : Nat} {key : Fdt.Name} {v : Value}

def frame (sp : PAddr) := sp+(-64)
def str (sp : PAddr) := frame sp+(-32)
def dst (sp : PAddr) := sp+8
def afterTag := rv_pc% KA.nodeProperty [22]
def commit := rv_pc% KA.nodeProperty [86]
def validName := rv_pc% KA.strAtOffset [33]

def size (dt : File) (j : Nat) := Fdt.word dt (j+4)
def index (dt : File) (j : Nat) := Fdt.word dt (j+8)
def used (dt : File) (j : Nat) := 12+Fdt.align4 (size dt j)
def start (dt : File) (j : Nat) := Fdt.word dt 12 + index dt j
def budget (dt : File) (j : Nat) := Fdt.word dt 32 - index dt j

/-- Exactly the bytes inspected by a successful property call.
The value may be arbitrary and may overlap the editable payload mask. -/
structure Record (dt : File) (mask : Mask) (limit j stop : Nat) (key : Fdt.Name) : Prop where
  tag : Word dt mask j 3
  fields : mask.outside (j+4) 8
  limitOk : limit ≤ dt.size
  payload : j+used dt j ≤ limit
  endAt : stop = j+used dt j
  strings : Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size
  inTable : index dt j < Fdt.word dt 32
  keyAt : Fdt.cstr dt (start dt j) (budget dt j) = some key
  inside : key.length < budget dt j
  ascii : ∀ i : Fin key.length, (Dtb.byte dt (start dt j + i.val)).toNat < 128
  span : mask.outside (start dt j) (key.length+1)

/-- Immutable fields of the published Fdt descriptor. -/
structure Descriptor (d : Data) (dt : File) : Prop where
  text : ∀ cs, fetch d cs .ld (.lit (KA.deviceTree+0)) = some (.ptr 0)
  size : ∀ cs, fetch d cs .ld (.lit (KA.deviceTree+8)) = some (.lit (addr dt.size))
  beginAt : ∀ cs, fetch d cs .lwu (.lit (KA.deviceTree+28)) = some (.lit (addr (Fdt.word dt 12)))
  bytes : ∀ cs, fetch d cs .lwu (.lit (KA.deviceTree+48)) = some (.lit (addr (Fdt.word dt 32)))

/-- Caller-provided result area and values preserved across NodeProperty::parse.
The search iterator and the tree walker place stream and result in opposite orders. -/
structure ABI where
  out : PAddr
  ra : PAddr
  s0 : Value
  s1 : Value
  s2 : Value
  s3 : Value

def nested (sp cur : PAddr) : ABI :=
  ⟨dst sp,resume,.lit cur,.lit KA.deviceTree,.lit 0x03000000,.lit 3⟩

structure Return (s : Model) (sp : PAddr) (abi : ABI) : Prop where
  stack : s.regs.get 2 = .lit sp
  ret : s.regs.get 1 = .lit abi.ra
  s0 : s.regs.get 8 = abi.s0
  s1 : s.regs.get 9 = abi.s1
  s2 : s.regs.get 18 = abi.s2
  bound : s.regs.get 19 = abi.s3

structure Call (s : Model) (sp cur : PAddr) (abi : ABI) : Prop extends Return s sp abi where
  dst : s.regs.get 10 = .lit abi.out
  cursorArg : s.regs.get 11 = .lit cur
  callerArg : s.regs.get 12 = .lit KA.deviceTree

structure Fields (cs : Cells) (abi : ABI) (dt : File) (j len : Nat) : Prop where
  name : Slot cs (abi.out+0) (.ptr (addr (start dt j)))
  width : Slot cs (abi.out+8) (.lit (addr len))
  value : Slot cs (abi.out+16) (.ptr (addr (j+12)))
  bytes : Slot cs (abi.out+24) (.lit (addr (size dt j)))

def Safe (xs ys : Cells) (sp cur : PAddr) (abi : ABI) : Prop :=
  ∀ a v, offset (abi.out+32) ≤ offset a → SkipReturn.Clear sp cur a →
    Slot xs a v → Slot ys a v

structure Area (d : Data) (sp cur : PAddr) (abi : ABI := nested sp cur) : Prop where
  base : Frame d sp cur
  ra : Writable d (frame sp+56) 8
  s0 : Writable d (frame sp+48) 8
  s1 : Writable d (frame sp+40) 8
  s2 : Writable d (frame sp+32) 8
  link : Writable d (str sp+24) 8
  name : Writable d (abi.out+0) 8
  width : Writable d (abi.out+8) 8
  value : Writable d (abi.out+16) 8
  len : Writable d (abi.out+24) 8
  slots : offset (str sp+24)+8 ≤ offset (frame sp+32) ∧
    offset (frame sp+32)+8 ≤ offset (frame sp+40) ∧
    offset (frame sp+40)+8 ≤ offset (frame sp+48) ∧
    offset (frame sp+48)+8 ≤ offset (frame sp+56) ∧
    offset (frame sp+56)+8 ≤ offset (abi.out+0)
  order : offset (abi.out+0)+8 ≤ offset (abi.out+8) ∧
    offset (abi.out+8)+8 ≤ offset (abi.out+16) ∧
    offset (abi.out+16)+8 ≤ offset (abi.out+24) ∧
    offset (abi.out+24)+8 ≤ offset (abi.out+32)
  before : offset (frame sp+56)+8 ≤ offset (cur+0)
  apart : offset (abi.out+24)+8 ≤ offset (cur+0) ∨ offset (cur+8)+8 ≤ offset (abi.out+0)
  stream : offset (cur+0)+8 ≤ offset (cur+8)

def spill (cs : Cells) (sp : PAddr) (abi : ABI) :=
  (Cell.mk (offset (frame sp+32)) 8 abi.s2).put
    ((Cell.mk (offset (frame sp+40)) 8 abi.s1).put
      ((Cell.mk (offset (frame sp+48)) 8 abi.s0).put
        ((Cell.mk (offset (frame sp+56)) 8 (.lit abi.ra)).put cs)))

def advanced (cs : Cells) (sp cur : PAddr) (abi : ABI) (stop limit : Nat) :=
  saved (spill cs sp abi) cur (addr stop) (addr (limit-stop))

def pushed (cs : Cells) (sp : PAddr) :=
  (Cell.mk (offset (str sp+24)) 8 (.lit commit)).put cs

structure Preserved (s : Model) (abi : ABI) (dt : File) (j : Nat) : Prop where
  result : s.regs.get 8 = .lit (abi.out)
  len : s.regs.get 9 = .lit (addr (size dt j))
  payload : s.regs.get 18 = .ptr (addr (j+12))
  bound : s.regs.get 19 = abi.s3

structure AtString (s : Model) (sp : PAddr) (abi : ABI) (dt : File) (j : Nat) : Prop
    extends Preserved s abi dt j where
  stack : s.regs.get 2 = .lit (frame sp)
  ra : s.regs.get 1 = .lit commit
  tree : s.regs.get 10 = .lit KA.deviceTree
  name : s.regs.get 11 = .lit (addr (index dt j))

structure Valid (d : Data) (dt : File) (mask : Mask) (sp cur : PAddr) (caller : Value)
    (limit j stop : Nat) : Prop where
  src : Source d dt
  ro : Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask
  desc : Descriptor d dt
  area : Area d sp cur
  buffer : SkipEnter.Validate.Buffer d (str sp) (str sp) (str sp+24)
  callerEq : caller = .lit KA.deviceTree
  item : ∃ key, Record dt mask limit j stop key

end M0.Runtime.Reloc.Family.Queries.SkipProperty
