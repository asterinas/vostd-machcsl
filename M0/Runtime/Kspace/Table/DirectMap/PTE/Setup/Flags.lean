import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Prefix

/-! The two flag loads are justified by the caller's two-byte store
and ownership of the current memory spans. The pointer to the guard
comes from the first field of the freshly constructed entry. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1950000

variable {s t u v : State} {b : BootConfig} {d n : Nat} {l : Page} {a guard pte idx : PAddr} {m : Memory} {exec : Bool}

variable {old pa va : PAddr} {i : Nat}

structure Flags (m : Memory) (d : Nat) (exec : Bool := false) : Prop where
  low : Read imageBank m (Stack.addr d + 210) 1 4
  high : Read imageBank m (Stack.addr d + 211) 1 (PageEntry.perms exec)

def obtained (s : State) (d : Nat) (l : Page) (exec : Bool := false) :=
  ((s.set 6 4).set 5 ((PageEntry.perms exec).setWidth 64)).set 9 (Check.guardAt l d + 8)

open Iris.BI Iris.ProofMode

theorem parts [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (room : Cursor.Room d) (space : Walk.StackSpace m) (request : Enter.RequestFor m d l pa exec) :
    owns (GF := GF) m ⊢ ⌜Flags m d exec⌝ := by
  have first := Invoke.single room space 210
  have last := Invoke.single room space 211
  have addr : (physical (Stack.addr d + 211)).toNat =
      (physical (Stack.addr d + 210)).toNat + 1 := by
    have pa : (physical (Stack.addr d + 210)).toNat = initStackPA.toNat + (d+210) :=
      first.offset
    exact last.offset.trans (by rw [pa]; omega)
  have a := Segment.subword (GF := GF) (p := physical (Stack.addr d + 210)) (i := 0)
    request.flags.2 (by rfl) (by decide)
  have b := Segment.subword (GF := GF) (i := 1) request.flags.2 addr (by decide)
  iintro H
  ihave %low := a $$ H
  ihave %high := b $$ H
  ipureintro
  cases exec <;> exact ⟨⟨first.ok,low⟩,⟨last.ok,high⟩⟩

theorem flagsRun (h : Ready b s a d l old pa i va exec)
    (bytes : Flags (current s d l pa).mem d exec) :
    Early.run flagsPC (current s d l pa) flags imageBank =
      some (saveItemPC,obtained (current s d l pa) d l exec) := by
  have record := h.layout.record h.record (h.layout.pushEdit s)
  have addr : Stack.addr d + 210 + 1 = Stack.addr d + 211 := by rw [BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% flags) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) bytes.low (by exact BitVec.add_zero _),
    PadIntegral.load (op := .lbu) bytes.high (by exact addr),
    PadIntegral.load (op := .ld) record.guard (by exact BitVec.add_zero _)]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.PTE.Setup
