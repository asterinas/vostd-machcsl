import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Bits
import M0.Certificates.Family.Queries.FindNext.Ordinary.Divide

/-! The long-name search preserves the caller's iterator and saved frame.
Only its successful return publishes an index. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j index n size k : Nat} {s t u : Model} {r σ : Regs} {cs : Cells}
  {p a : PAddr} {v : Value}

def ret := rv_pc% KA.splitNext [49]

structure Live (s : Model) (r : Regs) (w : Window) (j size : Nat) : Prop
    extends PatternByte s r w j size where
  ra : s.regs.get 1 = .lit ret

structure Begin (s : Model) (r : Regs) (w : Window) (j size : Nat) : Prop
    extends Live s r w j size where
  target : s.regs.get 10 = .lit 64
  name : s.regs.get 11 = .ptr (addr (j+4))
  length : s.regs.get 12 = .lit (addr size)

structure Current (s : Model) (r : Regs) (w : Window) (j size index : Nat) : Prop
    extends Begin s r w j size where
  used : s.regs.get 13 = .lit (addr index)

structure Bound (s : Model) (r : Regs) (w : Window) (j size index : Nat) : Prop
    extends Current s r w j size index where
  stop : s.regs.get 14 = .lit (addr (size-16))

structure Bulk (s : Model) (r : Regs) (w : Window) (j size index : Nat) : Prop
    extends Bound s r w j size index where
  pattern : s.regs.get 15 = .lit repeated
  minuend : s.regs.get 16 = .lit bias
  mask : s.regs.get 17 = .lit Ascii.mask

def Complete (mask : Mask) (d : Data) (w : Window) (r : Regs)
    (j size : Nat) (pc : PAddr) (s : Model) :=
  ∃ n t, Family.run mask d pc s n = some (atMarker (marker d j size),t) ∧
    Located t r w j size (marker d j size) ∧ t.cells = s.cells

theorem Complete.step (tail : Complete mask d w r j size p t)
    (run : Family.step mask d a s = some (p,t))
    (cs : t.cells = s.cells := by rfl) : Complete mask d w r j size a s := by
  obtain ⟨k,u,rest,out,kept⟩ := tail
  refine ⟨k+1,u,?_,out,kept.trans cs⟩
  rw [Family.run,run,Option.bind_some]
  exact rest

theorem Complete.path (tail : Complete mask d w r j size p t)
    (run : Family.run mask d a s n = some (p,t))
    (cs : t.cells = s.cells := by rfl) : Complete mask d w r j size a s := by
  obtain ⟨k,u,rest,out,kept⟩ := tail
  refine ⟨n+k,u,?_,out,kept.trans cs⟩
  rw [run_split,run,Option.bind_some]
  exact rest

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
