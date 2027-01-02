import M0.Certificates.Family.Queries.FindNext.Opening.Padding.Spec

/-! The scan in front of the root name counts NOPs in a register,
whereas the scan after the name writes each increment to the stack.
No write occurs in this first loop. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {start j k limit stop len : Nat}

open Padding (Pads)

def enter := rv_pc% KA.nodeFind [41]
def probe := rv_pc% KA.nodeFind [46]
def advance := rv_pc% KA.nodeFind [59]
def check := rv_pc% KA.nodeFind [65]
def beginName := rv_pc% KA.nodeFind [67]

/-- Preserve the path split, saved registers, stack and cursor. -/
def Stable (s t : Model) : Prop :=
  t.cells = s.cells ∧ ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 12 → i ≠ 13 → i ≠ 14 →
    i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 21 → i ≠ 25 → i ≠ 27 → t.regs.get i = s.regs.get i

omit [Stack.Window] in
theorem Stable.trans {u : Model} (l : Stable s t) (r : Stable t u) : Stable s u :=
  ⟨r.1.trans l.1,fun i a b c d e f g h j k m =>
    (r.2 i a b c d e f g h j k m).trans (l.2 i a b c d e f g h j k m)⟩

structure Start (s : Model) (cur : PAddr) (start limit : Nat) : Prop where
  cursor : s.regs.get 9 = .lit cur
  width : s.regs.get 12 = .lit 4
  total : s.regs.get 23 = .lit (addr (limit-start))
  pos : Position s.cells cur start (limit-start)

structure Scan (s : Model) (start j limit : Nat) : Prop where
  total : s.regs.get 23 = .lit (addr (limit-start))
  left : s.regs.get 27 = .lit (addr (limit-j-4))
  base : s.regs.get 13 = .ptr (addr start)
  nop : s.regs.get 14 = .lit 0x04000000
  room : s.regs.get 15 = .lit 7
  previous : s.regs.get 12 = .lit (-addr (j-start)+4)
  delta : s.regs.get 16 = .lit (addr (j-start))

structure Current (s : Model) (start j limit : Nat) : Prop where
  total : s.regs.get 23 = .lit (addr (limit-start))
  left : s.regs.get 27 = .lit (addr (limit-j-4))
  pointer : s.regs.get 21 = .ptr (addr j)
  consumed : s.regs.get 25 = .lit (addr (j-start))

structure Seen (s : Model) (start j limit k : Nat) : Prop extends Current s start j limit where
  base : s.regs.get 13 = .ptr (addr start)
  nop : s.regs.get 14 = .lit 0x04000000
  room : s.regs.get 15 = .lit 7
  previous : s.regs.get 12 = .lit (-addr (j-start)+4)
  tag : s.regs.get 16 = .lit (addr k <<< 24)

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
