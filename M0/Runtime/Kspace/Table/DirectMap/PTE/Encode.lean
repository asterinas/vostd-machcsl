import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode.Input

/-! Reuse PageEntry.valid for both ISA policies. The encoder uses
the stack directly below Entry::replace and returns to instruction
189. The same verified encoder is used by descriptor mapping. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {exec : Bool} {s t u : State} {d : Nat} {l : Page} {word pa : PAddr}

open Iris.BI Iris.ProofMode

theorem preserves (room : Cursor.Room d) (lower : 320 ≤ d)
    (post : Item.Post u s d l pa exec) (done : PageEntry.Post s t pa (Leaf.byte word) exec)
    {q : PAddr} {n : Nat} {x : BitVec (8*n)} (w : Word s.mem q n x)
    (above : initStackPA.toNat + Setup.depth d ≤ q.toNat) : Word t.mem q n x := by
  have frame := spill room lower post
  have atTop := frame.endAt
  have adjacent := frame.adjacent
  exact done.writes.keep w (.inl (by omega))

theorem encodedAt (post : PageEntry.Post s t pa (Leaf.byte word) exec) :
    t.regs.get 10 = Borrow.Encode.pageBits pa |||
      PageEntry.bits (PageEntry.enabled (Leaf.byte word)) exec :=
  post.out

theorem encoded (post : PageEntry.Post s t 0 (Leaf.byte word)) :
    t.regs.get 10 = if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27 := by
  rw [encodedAt post]
  cases h : PageEntry.enabled (Leaf.byte word) <;> rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (room : Cursor.Room d) (lower : 320 ≤ d) (post : Item.Post u s d l pa exec)
    (isa : ExtensionBits s.mem word) (check : Borrow.Encode.guardMask &&& pa = 0 := by decide +kernel) :
    Binary.path phys K cpu cfg Item.exitPC (s.own cpu) PageEntry.rows Item.returnPC
      iprop(∃ t : State, ⌜PageEntry.Post s t pa (Leaf.byte word) exec⌝ ∗ t.own cpu) := by
  have ret : jumpPc (s.regs.get 1) = Item.returnPC := by rw [post.ra]; decide +kernel
  intro code valid
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %armed := Segment.subword (p := physical (KA.isaExtensions+16)) (i := 0)
    isa.armed (by decide +kernel) (by decide) $$ Hm
  ihave %mask := Segment.subword (p := physical (KA.isaExtensions+11)) (i := 3)
    isa.mask (by decide +kernel) (by decide) $$ Hm
  have h := input (word := word) room lower post armed mask check
  have call := PageEntry.valid cpu hc image access h
  unfold Binary.Contract.Valid at call
  dsimp only [PageEntry.contract] at call
  rw [show Update.fromReprPC = Item.exitPC by rfl,ret] at call
  have path := call code valid
  unfold Binary.resumeAt State.own at path
  iapply path
  iframe Hw Hc Hclk Hp HT Hr Hm HΦ

end M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
