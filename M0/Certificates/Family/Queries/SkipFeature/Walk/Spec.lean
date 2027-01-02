import M0.Certificates.Family.Queries.SkipFeature.Proof

/-! The child iterator in extensionInit saves the original cursor, validates
the child's name and constructs a distinct slice for its properties. It
then rewinds the shared cursor before calling skip_current_node. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

def start := rv_pc% KA.extensionInit [63]
def opened := rv_pc% KA.extensionInit [82]
def scanned := rv_pc% KA.extensionInit [96]
def checked := rv_pc% KA.extensionInit [102]
def invoke := rv_pc% KA.extensionInit [133]
def resume := rv_pc% KA.extensionInit [142]

structure Frame where
  top : Nat
  parent : PAddr
  size : PAddr

def Frame.sp (f : Frame) := Stack.addr f.top
def Frame.cur (f : Frame) := f.sp+200
def Frame.tmp (f : Frame) := f.sp+472
def Frame.localSP (f : Frame) := f.sp+(-32)
def Frame.stream (f : Frame) : Region := ⟨f.top+16,f.top+200,16⟩
def Frame.name (f : Frame) : Region := ⟨f.top,f.top+472,16⟩
def Frame.write (f : Frame) (i : Nat) := f.stream.write i || f.name.write i
def Frame.keep (f : Frame) (x : Cell) := f.stream.stable x && f.name.stable x
def Frame.data (f : Frame) (img : Image) (dt : File) :=
  {Feature.data img dt with writable := f.write}
def Frame.valid (f : Frame) :=
  f.top%8 = 0 ∧ 192 ≤ f.top ∧ f.top+488 ≤ Stack.size ∧ f.top+488 ≤ 0x3ee8

instance (f : Frame) : Decidable f.valid := by unfold Frame.valid; infer_instance

structure Live (f : Frame) (r : Regs) : Prop where
  stack : r.get 2 = .lit f.sp
  cursor : r.get 8 = .lit f.cur
  beginTag : r.get 9 = .lit 1
  nop : r.get 27 = .lit 4

structure Saved (f : Frame) (cs : Cells) : Prop where
  tree : Slot cs (f.sp+232) (.lit KA.deviceTree)
  parent : Slot cs (f.sp+240) (.ptr f.parent)
  len : Slot cs (f.sp+248) (.lit f.size)

structure Cursor (f : Frame) (cs : Cells) (j len : Nat) : Prop where
  ptr : Slot cs (f.sp+200) (.ptr (addr j))
  left : Slot cs (f.sp+208) (.lit (addr len))

structure Input (f : Frame) (s : Model) (j len : Nat) : Prop extends Live f s.regs where
  saved : Saved f s.cells
  pos : Cursor f s.cells j len

/-- s6 and s8 keep the cursor at BEGIN_NODE throughout name handling. -/
structure Opened (f : Frame) (s : Model) (j len : Nat) : Prop extends Input f s (j+4) len where
  whole : s.regs.get 22 = .lit (addr (len+4))
  orig : s.regs.get 24 = .ptr (addr j)

structure Named (f : Frame) (s : Model) (j len n : Nat) : Prop extends Opened f s j len where
  text : s.regs.get 10 = .ptr (addr (j+4))
  count : s.regs.get 11 = .lit (addr n)

structure Ready (f : Frame) (s : Model) (j len n : Nat) : Prop extends Opened f s j len where
  text : s.regs.get 18 = .ptr (addr (j+4))
  count : s.regs.get 19 = .lit (addr n)
  dataPtr : s.regs.get 21 = .ptr (addr (j+4+Fdt.align4 (n+1)))
  dataLen : s.regs.get 25 = .lit (addr (len-Fdt.align4 (n+1)))

structure Call (f : Frame) (s : Model) (j len n : Nat) : Prop extends Live f s.regs where
  ret : s.regs.get 1 = .lit resume
  arg : s.regs.get 10 = .lit f.cur
  dt : s.regs.get 11 = .lit KA.deviceTree
  text : s.regs.get 18 = .ptr (addr (j+4))
  count : s.regs.get 19 = .lit (addr n)
  tree : s.regs.get 20 = .lit KA.deviceTree
  dataPtr : s.regs.get 21 = .ptr (addr (j+4+Fdt.align4 (n+1)))
  whole : s.regs.get 22 = .lit (addr (len+4))
  length : s.regs.get 23 = .lit f.size
  orig : s.regs.get 24 = .ptr (addr j)
  dataLen : s.regs.get 25 = .lit (addr (len-Fdt.align4 (n+1)))
  parent : s.regs.get 26 = .ptr f.parent
  pos : Cursor f s.cells j (len+4)

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
