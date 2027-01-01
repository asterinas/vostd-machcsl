import M0.Runtime.Kspace.Table.DirectMap.Forward.Inside.Spec

/-! Leave a full table of 4 KiB or 2 MiB leaves. The instruction
stream clears the active guard tag, raises
the live level and stores the next VA. The lock level is unchanged. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr} {g : Page}

def boundsPC := rv_pc% KA.moveForward [57]
def missingPC := rv_pc% KA.moveForward [43]
def rows := (code before ++ [(shiftPC,shift)]) ++ code (((align ++ probe) ++ (clear ++ raise)) ++ write)

theorem size : rows.length = 43 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def Allowed : Page → Page → Prop
  | .base,g => g = .large .second ∨ g = .large .third
  | .large .second,g => g = .large .third
  | _,_ => False

def parent : Page → Page
  | .base => .large .second
  | .large .second => .large .third
  | _ => .large .fourth

def guardAddr (base : PAddr) : Page → PAddr
  | .base => base
  | l => base + Check.slotOffset l

def InsideAt : Page → Page → PAddr → Prop
  | .base,g,start => g = .large .third →
      Check.shiftedLevel (.large .second) (advanceAt start .base) &&& 511 ≠ 0
  | _,_,_ => True

structure ReadyAt (s : State) (base sp start : PAddr) (l g : Page) : Prop
    extends Forward.ReadyAt s base sp start l g where
  guard : Allowed l g
  edge : Inside.index l start = 0
  inside : InsideAt l g start
  active : Read imageBank s.mem (guardAddr base l) 8 1
  lowStack : (physical (sp + (-8))).toNat + 8 ≤ (physical (guardAddr base l)).toNat
  lowValue : (physical (guardAddr base l)).toNat + 8 ≤ (physical (base+80)).toNat
  lowLevel : (physical (base+80)).toNat + 8 ≤ (physical (base+104)).toNat
  lowCurrent : (physical (base+104)).toNat + 1 ≤ (physical (base+105)).toNat

abbrev Ready (s : State) (base sp start : PAddr) (g : Page) :=
  ReadyAt s base sp start .base g

structure PostAt (s t : State) (base sp start : PAddr) (l g : Page) : Prop where
  stack : t.regs.get 2 = sp
  ra : t.regs.get 1 = s.regs.get 1
  value : Read imageBank t.mem (base + 80) 8 (advanceAt start l)
  keeps : ∀ k : BitVec 5, k ∉ [1,2,5,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  edits : ∃ m n o, Writes s.mem m (physical (sp + (-8))) 8 ∧
    Writes m n (physical (guardAddr base l)) 8 ∧ Writes n o (physical (base+104)) 1 ∧
    Writes o t.mem (physical (base+80)) 8
  empty : Read imageBank t.mem (guardAddr base l) 8 0
  level : Read imageBank t.mem (base + 104) 1 (parent l).level
  current : Read imageBank t.mem (base + 105) 1 g.level

abbrev Post (s t : State) (base sp start : PAddr) (g : Page) :=
  PostAt s t base sp start .base g

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp start : PAddr) (l g : Page) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostAt s t base sp start l g⌝ ∗ t.own cpu

abbrev contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp start : PAddr) (g : Page) :=
  contractAt (GF := GF) cpu s base sp start .base g

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
