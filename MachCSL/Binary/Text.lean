import MachCSL.Binary.Elf
import MachCSL.Binary.Decode

/-! Static code at runtime PCs. Translation and ownership are separate
obligations. A snapshot is only an elaboration input, never a proof premise. -/

namespace MachCSL.Binary

variable [platform : Board]
open Iris Iris.BI Iris.ProofMode

abbrev Code := List (Addr × Row)

/-- One contiguous executable range in link order. Starting PCs can overlap
the previous four-byte window when the first instruction was compressed. -/
structure Slice where
  start : Nat
  size : Nat
  bytes : Nat

abbrev Snapshot := List Slice

def lookup (s : Snapshot) (pc : Nat) : Option Nat := do
  let r ← s.find? (fun r => r.start ≤ pc && pc + 4 ≤ r.start + r.size)
  return (r.bytes >>> (8 * (pc - r.start))) % 2^32

/-- Check the entire fetch window lies in executable file data. -/
def Image.executable (img : Image) (pa : Nat) : Bool :=
  img.segments.any fun s =>
    s.flags &&& 1 == 1 && s.pa ≤ pa && pa + 4 ≤ s.pa + s.filesz

def Image.physical? (img : Image) (pc : Nat) : Option Nat := do
  let s ← img.segments.find? fun s =>
    s.flags &&& 1 == 1 && s.va ≤ pc && pc + 4 ≤ s.va + s.filesz
  return s.pa + (pc - s.va)

noncomputable def Image.decodeAt (img : Image) (pc : Nat) : Option LeanRV64D.instruction := do
  guard (pc % 2 == 0)
  let pa ← img.physical? pc
  decodeWord (img.word pa)

/-- The PC map is chosen by the client. It must also prove the actual
translation for each instruction using the appropriate MachCSL rules. -/
def codeOK (phys : Addr → Addr) (img : Image) : Code → Bool
  | [] => true
  | (pc, i) :: tail => img.word (phys pc).toNat == i.word && codeOK phys img tail

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

def windows (phys : Addr → Addr) (img : Image) : Code → IProp GF
  | [] => iprop(emp)
  | (pc, _) :: tail => iprop(imgBytes (phys pc) 4 (img.word (phys pc).toNat) ∗ windows phys img tail)

instance windows_persistent (phys : Addr → Addr) (img : Image) (xs : Code) :
    Persistent (windows (GF := GF) phys img xs) := by
  induction xs with
  | nil => rw [windows]; infer_instance
  | cons x xs ih => cases x; rw [windows]; infer_instance

theorem codeOK_append (phys : Addr → Addr) (img : Image) (xs ys : Code) :
    codeOK phys img (xs ++ ys) = (codeOK phys img xs && codeOK phys img ys) := by
  induction xs with
  | nil => simp [codeOK]
  | cons x xs ih => cases x; simp only [List.cons_append, codeOK, ih, Bool.and_assoc]

theorem windows_append (phys : Addr → Addr) (img : Image) (xs ys : Code) :
    windows (GF := GF) phys img (xs ++ ys) ⊢ windows phys img xs ∗ windows phys img ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, windows]
    iintro H
    iframe H
  | cons x xs ih =>
    cases x
    rw [List.cons_append, windows, windows]
    iintro ⟨Hx, Hxs⟩
    icases ih $$ Hxs with ⟨Ha, Hb⟩
    iframe Hx Ha Hb

/-- Turn a matched code window into the precise instruction fact used by
MachCSL. The Row checks both Sail reference decoders and RVC expansion. -/
theorem text_instr (img : Image) (pc pa : Addr) (i : Row)
    (hw : img.word pa.toNat = i.word) (hram : inRam pa 4)
    (heven : pc.toNat % 2 = 0) (hal : pa.toNat % 4 = pc.toNat % 4) :
    imgBytes pa 4 (img.word pa.toNat) ⊢ instrX (GF := GF) pc pa i.rvc i.op.ast := by
  rw [hw]
  exact i.instrAt pc pa hram heven hal

end MachCSL.Binary
