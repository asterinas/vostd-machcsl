import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Scratch

/-! The first halfword temporarily pairs a page level with one
flag byte. The other flag occupies the following byte, while the
kind remains at its original location in the caller's argument. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 600000

open PadIntegral (Read)

variable {exec : Bool} {m : Memory} {d : Nat} {l : Page} {pa : PAddr}

open Setup (sp localPA)

def joined (l : Page) : PAddr := (4 <<< 8) ||| l.tag
def half (l : Page) := Store.sh.value (joined l)

def paired (m : Memory) (d : Nat) (l : Page) :=
  put (localPA d 8) 2 (half l) m

def scratch (m : Memory) (d : Nat) (l : Page) (exec : Bool := false) := put (localPA d 10) 1 (PageEntry.perms exec) (paired m d l)

theorem legalHalf {addr : PAddr} (ok : Early.legal addr 8 imageBank = true) :
    Early.legal addr 2 imageBank = true := by
  simp only [Early.legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,RamBank.contains] at ok ⊢
  exact ⟨⟨⟨ok.1.1.1,by omega⟩,by omega⟩,ok.2.1,by omega⟩

theorem scratchWrites (layout : Setup.Layout d) (m : Memory) (l : Page) (exec : Bool := false) :
    Writes m (scratch m d l exec) (localPA d 8) 3 := by
  have first := layout.byteOffset 8
  have last := layout.byteOffset 10
  have set := Writes.store m (localPA d 8) 2 (half l)
  have one := Writes.store (paired m d l) (localPA d 10) 1 (PageEntry.perms exec)
  exact (set.widen (Nat.le_refl _) (by omega)).trans (one.widen (by omega) (by omega))

structure BytesReady (m : Memory) (d : Nat) (l : Page) (exec : Bool := false) : Prop where
  level : Read imageBank m (sp d + 8) 1 l.level
  low : Read imageBank m (sp d + 9) 1 4
  high : Read imageBank m (sp d + 10) 1 (PageEntry.perms exec)
  kind : Read imageBank m (Stack.addr d + 212) 1 2

theorem stored (layout : Setup.Layout d) (space : Walk.StackSpace m)
    (request : Enter.RequestFor m d l pa exec) :
    Word (scratch m d l exec) (localPA d 8) 2 (half l) ∧
    Word (scratch m d l exec) (localPA d 10) 1 (PageEntry.perms exec) ∧
    Word (scratch m d l exec) (physical (Stack.addr d + 212)) 1 2 := by
  have pair : Has m (localPA d 8) 2 :=
    Segment.narrow (space (layout.localRoom.slot 8).1.2) (by decide)
  have tag := Invoke.single layout.localRoom space 10
  have set := Writes.store m (localPA d 8) 2 (half l)
  have one := Writes.store (paired m d l) (localPA d 10) 1 (PageEntry.perms exec)
  have pos : (physical (Stack.addr d + 212)).toNat = initStackPA.toNat + (d+212) :=
    (Invoke.single layout.room space 212).offset
  have beginAt := layout.byteOffset 8
  have last := layout.byteOffset 10
  have high := layout.before
  exact ⟨one.keep (same pair _) (.inr (by omega)),same (set.has tag.space) _,
    (scratchWrites layout m l exec).keep request.kind.2 (.inl (by omega))⟩

open Iris.BI Iris.ProofMode

theorem readable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (layout : Setup.Layout d) (space : Walk.StackSpace m) (request : Enter.RequestFor m d l pa exec) :
    owns (GF := GF) (scratch m d l exec) ⊢ ⌜BytesReady (scratch m d l exec) d l exec⌝ := by
  obtain ⟨word,flag,kind⟩ := stored layout space request
  have after : (localPA d 9).toNat = (localPA d 8).toNat + 1 := by
    rw [layout.byteOffset 9,layout.byteOffset 8]
  have bytes : nthByte (n := 2) (half l) 0 = l.level ∧ nthByte (n := 2) (half l) 1 = 4 := by
    cases l with
    | base => decide +kernel
    | large level => cases level <;> decide +kernel
  iintro Hm
  ihave %level := Segment.subword (GF := GF) (i := 0) (p := localPA d 8) word rfl (by decide) $$ Hm
  ihave %low := Segment.subword (GF := GF) (i := 1) word after (by decide) $$ Hm
  ipureintro
  rw [bytes.1] at level
  rw [bytes.2] at low
  have legal := fun i h => (Invoke.single layout.localRoom space i h).ok
  exact ⟨⟨legal 8 (by decide),level⟩,⟨legal 9 (by decide),low⟩,
    ⟨legal 10 (by decide),flag⟩,⟨request.kind.1,kind⟩⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
