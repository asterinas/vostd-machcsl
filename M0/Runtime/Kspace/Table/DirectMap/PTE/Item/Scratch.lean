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
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old pa : PAddr}
    {d k : Nat} {n : BitVec 16}

open Setup (sp localPA)

def joined (limit : PAddr) : PAddr := (4 <<< 8) ||| (first limit).tag
def half (limit : PAddr) := Store.sh.value (joined limit)

def paired (m : Memory) (d : Nat) (limit : PAddr) :=
  put (localPA d 8) 2 (half limit) m

def scratch (m : Memory) (d : Nat) (limit : PAddr) := put (localPA d 10) 1 3 (paired m d limit)

theorem legalHalf {addr : PAddr} (ok : Early.legal addr 8 imageBank = true) :
    Early.legal addr 2 imageBank = true := by
  simp only [Early.legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,RamBank.contains] at ok ⊢
  exact ⟨⟨⟨ok.1.1.1,by omega⟩,by omega⟩,ok.2.1,by omega⟩

theorem scratchWrites (layout : Setup.Layout d) (m : Memory) (limit : PAddr) :
    Writes m (scratch m d limit) (localPA d 8) 3 := by
  have first := layout.byteOffset 8
  have last := layout.byteOffset 10
  have set := Writes.store m (localPA d 8) 2 (half limit)
  have one := Writes.store (paired m d limit) (localPA d 10) 1 3
  exact (set.widen (Nat.le_refl _) (by omega)).trans (one.widen (by omega) (by omega))

structure BytesReady (m : Memory) (d : Nat) (limit : PAddr) : Prop where
  level : Read imageBank m (sp d + 8) 1 (first limit).level
  low : Read imageBank m (sp d + 9) 1 4
  high : Read imageBank m (sp d + 10) 1 3
  kind : Read imageBank m (Stack.addr d + 212) 1 2

theorem stored (layout : Setup.Layout d) (space : Walk.StackSpace m)
    (request : Enter.Request m d limit pa) :
    Word (scratch m d limit) (localPA d 8) 2 (half limit) ∧
    Word (scratch m d limit) (localPA d 10) 1 3 ∧
    Word (scratch m d limit) (physical (Stack.addr d + 212)) 1 2 := by
  have pair : Has m (localPA d 8) 2 :=
    Segment.narrow (space (layout.localRoom.slot 8).1.2) (by decide)
  have tag := Invoke.single layout.localRoom space 10
  have set := Writes.store m (localPA d 8) 2 (half limit)
  have one := Writes.store (paired m d limit) (localPA d 10) 1 3
  have pos : (physical (Stack.addr d + 212)).toNat = initStackPA.toNat + (d+212) :=
    (Invoke.single layout.room space 212).offset
  have beginAt := layout.byteOffset 8
  have last := layout.byteOffset 10
  have high := layout.before
  exact ⟨one.keep (same pair _) (.inr (by omega)),same (set.has tag.space) _,
    (scratchWrites layout m limit).keep request.kind.2 (.inl (by omega))⟩

open Iris.BI Iris.ProofMode

theorem readable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (layout : Setup.Layout d) (space : Walk.StackSpace m) (request : Enter.Request m d limit pa) :
    owns (GF := GF) (scratch m d limit) ⊢ ⌜BytesReady (scratch m d limit) d limit⌝ := by
  obtain ⟨word,flag,kind⟩ := stored layout space request
  have after : (localPA d 9).toNat = (localPA d 8).toNat + 1 := by
    rw [layout.byteOffset 9,layout.byteOffset 8]
  have lo : nthByte (n := 2) (half limit) 0 = (first limit).level := by
    unfold half joined first; split <;> decide +kernel
  have hi : nthByte (n := 2) (half limit) 1 = 4 := by
    unfold half joined first; split <;> decide +kernel
  iintro Hm
  ihave %level := Segment.subword (GF := GF) (i := 0) (p := localPA d 8) word rfl (by decide) $$ Hm
  ihave %low := Segment.subword (GF := GF) (i := 1) word after (by decide) $$ Hm
  ipureintro
  rw [lo] at level
  rw [hi] at low
  have legal := fun i h => (Invoke.single layout.localRoom space i h).ok
  exact ⟨⟨legal 8 (by decide),level⟩,⟨legal 9 (by decide),low⟩,
    ⟨legal 10 (by decide),flag⟩,⟨request.kind.1,kind⟩⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
