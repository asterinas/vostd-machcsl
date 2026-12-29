import M0.Certificates.Checks.Topology.Fields

/-! Loop head after one or more core children. The parent and the saved
cpu-map outputs are stationary. Only the current slice and two scratch
copies of its last property pointer move across iterations. The kernel
checks all backing registers and the complete stack fact list. -/
namespace M0.Runtime.Reloc.Pattern.Topology
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

def frame := Child.counting false
def headPC : PAddr := (rv_pc% KA.skipNode [129])

structure Slice where
  root : Word
  total : Word
  cursor : Word
  left : Word

/-- A continuing core consumes 32 bytes. The final iteration consumes
only the two END_NODE tokens. Descent also consumes 28 bytes for
the parent and cluster, followed by the first core. -/
def coreRoom : Nat := 40
def mapRoom : Nat := 60 + coreRoom

def before : Slice := ⟨⟨.origin,0⟩,⟨.originalLen,0⟩,⟨.body,12⟩,⟨.remaining,coreRoom⟩⟩
def after : Bool → Slice
  | true => ⟨⟨.body,0⟩,⟨.remaining,mapRoom⟩,⟨.body,60⟩,⟨.remaining,coreRoom⟩⟩
  | false => ⟨⟨.origin,0⟩,⟨.originalLen,0⟩,⟨.body,44⟩,⟨.remaining,coreRoom - 32⟩⟩

def bank (a : Slice) : Bank := fun d =>
  match d.toNat with
  | 1 => .literal (rv_pc% KA.skipNode [127])
  | 2 => .literal (KA.sp - 0x3c0)
  | 5 => .literal 4
  | 6 => .literal 240
  | 7 => .literal 48
  | 8 => .literal (Stack.addr frame.cursor)
  | 9 => .literal KA.deviceTree
  | 10 => .lit a.left
  | 11 => .ptr a.cursor
  | 12 => .literal 2
  | 13 => .literal 0x2000000
  | 14 => .literal 0x2000000
  | 15 => .literal 0
  | 16 => .literal 0
  | 17 => .literal 0xff00
  | 18 => .literal 0x1000000
  | 19 => .literal 3
  | 28 => .literal (-65)
  | 29 => .literal (-64)
  | 30 => .literal 244
  | 31 => .literal (-113)
  | _ => .reg d

def facts (a : Slice) : Facts :=
  [⟨0x3bf8,4,.literal 2⟩, ⟨0x3db8,8,.lit a.left⟩,
   ⟨0x3db0,8,.ptr a.cursor⟩, ⟨0x3c10,8,.literal 4⟩,
   ⟨0x3c08,8,.ptr (a.cursor.shift (-8))⟩, ⟨0x3c00,8,.literal 3⟩,
   ⟨0x3b90,8,.literal 0⟩, ⟨0x3ba0,8,.literal 3⟩,
   ⟨0x3b98,8,.ptr ⟨.names,267⟩⟩, ⟨0x3b30,8,.reg 27⟩,
   ⟨0x3b38,8,.reg 26⟩, ⟨0x3b40,8,.reg 25⟩,
   ⟨0x3b48,8,.reg 24⟩, ⟨0x3b50,8,.reg 23⟩,
   ⟨0x3b58,8,.reg 22⟩, ⟨0x3b60,8,.reg 21⟩,
   ⟨0x3b68,8,.reg 20⟩, ⟨0x3b70,8,.literal 3⟩,
   ⟨0x3b78,8,.ptr (a.cursor.shift (-8))⟩, ⟨0x3b80,8,.literal 4⟩,
   ⟨0x3b88,8,.literal (KA.sp - 0x408)⟩, ⟨0x3ba8,8,.literal (rv_pc% KA.nodeProperty [86])⟩,
   ⟨0x3bd0,8,.literal 0x3000000⟩, ⟨0x3bd8,8,.literal KA.deviceTree⟩,
   ⟨0x3be0,8,.literal (Stack.addr frame.cursor)⟩, ⟨0x3be8,8,.literal (rv_pc% KA.skipNode [95])⟩,
   ⟨0x3bb0,8,.reg 23⟩, ⟨0x3bb8,8,.reg 22⟩,
   ⟨0x3bc0,8,.reg 21⟩, ⟨0x3bc8,8,.reg 20⟩,
   ⟨0x3c18,8,.literal 3⟩, ⟨0x3c20,8,.literal 0x1000000⟩,
   ⟨0x3c28,8,.literal KA.deviceTree⟩, ⟨0x3c30,8,.literal (Stack.addr frame.cursor)⟩,
   ⟨0x3c38,8,.literal (rv_pc% KA.skipNode [127])⟩, ⟨0x3c48,8,.literal 0⟩,
   ⟨0x3c58,8,.literal 8⟩, ⟨0x3c50,8,.ptr (a.root.shift 16)⟩,
   ⟨0x3bf0,8,.reg 25⟩, ⟨0x3c68,8,.literal 3⟩,
   ⟨0x3c70,8,.literal 0x1000000⟩, ⟨0x3c78,8,.literal KA.deviceTree⟩,
   ⟨0x3c80,8,.literal (Stack.addr frame.cursor)⟩, ⟨0x3c88,8,.literal (rv_pc% KA.skipNode [127])⟩,
   ⟨0x3c98,8,.literal 0⟩, ⟨0x3ca8,8,.literal 7⟩,
   ⟨0x3ca0,8,.ptr (a.root.shift 4)⟩, ⟨0x3c40,8,.reg 25⟩,
   ⟨0x3c60,8,.reg 21⟩, ⟨0x3cb8,8,.ptr a.root⟩,
   ⟨0x3cc0,8,.lit a.total⟩, ⟨0x3cc8,8,.literal (Stack.addr frame.cursor)⟩,
   ⟨0x3cd0,8,.literal (Stack.addr frame.out)⟩, ⟨0x3cd8,8,.literal (rv_pc% KA.fdtChild [115])⟩,
   ⟨0x3e30,8,.lit ⟨.parentLen,0⟩⟩, ⟨0x3e28,8,.ptr ⟨.outer,0⟩⟩,
   ⟨0x3e20,8,.lit (a.total.shift (-12))⟩, ⟨0x3e18,8,.ptr (a.root.shift 12)⟩,
   ⟨0x3e10,8,.literal KA.deviceTree⟩, ⟨0x3e08,8,.literal 7⟩,
   ⟨0x3e00,8,.ptr (a.root.shift 4)⟩, ⟨0x3c90,8,.reg 21⟩,
   ⟨0x3cb0,8,.literal (Stack.addr frame.cursor)⟩, ⟨0x3cf0,8,.literal 7⟩,
   ⟨0x3ce8,8,.ptr (a.root.shift 4)⟩, ⟨0x3cf8,8,.reg 19⟩,
   ⟨0x3d00,8,.reg 18⟩, ⟨0x3d08,8,.reg 9⟩,
   ⟨0x3d10,8,.reg 8⟩, ⟨0x3d18,8,.literal frame.ret⟩,
   ⟨0x3df8,1,.literal 0⟩, ⟨0x3dd0,8,.literal KA.deviceTree⟩,
   ⟨0x3dd8,8,.ptr ⟨.outer,0⟩⟩, ⟨0x3de0,8,.lit ⟨.parentLen,0⟩⟩]

def head (a : Slice) : State := ⟨bank a,facts a⟩

def input (first : Bool) := if first then start frame mapRoom else head before
def pc (first : Bool) := if first then KA.fdtChild else headPC

def checkCore (first : Bool) (form : Form) : Bool :=
  match run (reads first form) (Child.writable frame) (pc first) (input first) (cost first form) with
  | none => false
  | some (pf,t) => pf == headPC && decide (Same t (head (after first)))

def Final (t : State) : Prop :=
  t.regs.get 1 = .literal frame.ret ∧ t.regs.get 2 = .literal (Stack.addr frame.sp) ∧
  t.regs.get 3 = .reg 3 ∧ t.regs.get 4 = .reg 4 ∧ t.regs.get 8 = .reg 8 ∧
  t.regs.get 9 = .reg 9 ∧ t.regs.get 18 = .reg 18 ∧
  (∀ d : Reg, 19 ≤ d.toNat → d.toNat ≤ 27 → t.regs.get d = .reg d) ∧
  lookup frame.cursor 8 t.cells = some (.ptr ⟨.body,20⟩) ∧
  lookup (frame.cursor+8) 8 t.cells = some (.lit ⟨.remaining,coreRoom - 8⟩) ∧
  lookup frame.out 8 t.cells = some (.ptr ⟨.origin,4⟩) ∧
  lookup (frame.out+8) 8 t.cells = some (.literal 7) ∧
  lookup (frame.out+16) 8 t.cells = some (.literal KA.deviceTree) ∧
  lookup (frame.out+24) 8 t.cells = some (.ptr ⟨.origin,12⟩) ∧
  lookup (frame.out+32) 8 t.cells = some (.lit ⟨.originalLen,-12⟩)

instance (t : State) : Decidable (Final t) := by unfold Final; infer_instance

def checkClose : Bool :=
  match run closeReads (Child.writable frame) headPC (head before) 11 with
  | none => false
  | some (pf,t) => pf == frame.ret && decide (Final t)

end M0.Runtime.Reloc.Pattern.Topology
