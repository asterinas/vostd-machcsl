import M0.Runtime.Kspace.Table.Boot.Linear.Resume

/-! Both smaller-page paths use the same freshly published level-two
guard. They start at its first slot because the completed prefix ends
on a GiB boundary. The page belongs to the allocated RAM region. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u z : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem Attached.childRegion (h : Attached img b s u t r a word) :
    Memset.Region b.ram (newPage b r a) 4096 := by
  obtain ⟨_,⟨_,⟨_,ret,_⟩,_⟩,_⟩ := h.trace
  obtain ⟨_,_,_,_,_,fresh,_⟩ := ret.pick
  exact fresh.2.1

theorem secondIndex (base : Cursor.Range b.limit) :
    Check.shiftedLevel (.large .second) (direct (offset (count b))) &&& 511 = Table.Enter.ord 0 := by
  have align := aligned base (Nat.le_refl (count b))
  change (direct (offset (count b)) >>> (21 : Nat)) &&& 511 = BitVec.ofNat 64 0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  change ((direct (offset (count b))).toNat / 2^21 &&& (2^9-1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem ResumeRegs.transfer (regs : ResumeRegs b t)
    (keep : ∀ k : BitVec 5, k ∈ [8,9,18,19,20,21,22,23,24,25,26] → z.regs.get k = t.regs.get k) :
    ResumeRegs b z :=
  ⟨(keep 8 (by decide)).trans regs.cursor,(keep 9 (by decide)).trans regs.arg,
    (keep 18 (by decide)).trans regs.token,(keep 19 (by decide)).trans regs.location,
    (keep 20 (by decide)).trans regs.factor,(keep 21 (by decide)).trans regs.tag,
    (keep 22 (by decide)).trans regs.bias,(keep 23 (by decide)).trans regs.levelMax,
    (keep 24 (by decide)).trans regs.one,(keep 25 (by decide)).trans regs.mask,
    (keep 26 (by decide)).trans regs.metaPtr⟩

theorem ResumeRegs.after {base child : PAddr} {step : Resume.Step} (regs : ResumeRegs b t)
    (post : Resume.Post t z base child step) : ResumeRegs b z := by
  apply regs.transfer
  have ok : ∀ k ∈ ([8,9,18,19,20,21,22,23,24,25,26] : List (BitVec 5)),
      k ∉ [10,11,12,13] := by decide +kernel
  exact fun k hk => post.keeps k (ok k hk)

def nextPage : Resume.Step → Page
  | .third => .large .second
  | .second => .base

theorem nextGuard {child va : PAddr} {step : Resume.Step}
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step)
    (start : PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 48 + 80) 8 va)
    (space : Walk.StackSpace t.mem) :
    Check.Guard z.mem child cursorDepth (nextPage step) va ∧ Walk.StackSpace z.mem := by
  obtain ⟨_,level,guard⟩ := post.writes
  have focus : PadIntegral.Read imageBank z.mem (Stack.addr cursorDepth + 48 + 80) 8 va :=
    ⟨start.1,guard.keep (level.keep start.2 (by decide +kernel))
      (by cases step <;> decide +kernel)⟩
  refine ⟨?_,fun ok => guard.has (level.has (space ok))⟩
  cases step <;> exact ⟨post.active,post.ptr,focus⟩

theorem Attached.afterResume (h : Attached img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (post : Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third) :
    Check.Guard z.mem (newPage b r a) cursorDepth (.large .second) (direct (offset (count b))) ∧
    Walk.StackSpace z.mem := by
  obtain ⟨cursor,space⟩ := h.cursor p entry small
  exact nextGuard post cursor.start space

/-- Both tail paths inspect the new zero page without modifying it.
Frame the updated parent, root, remaining cache and free pool together. -/
theorem frameExpanded [Board] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {cpu : CPU} {K : IProp GF}
    {pc dest : PAddr} {rows : Binary.Code} {real : BootImage} {w : State}
    (path : Binary.path phys K cpu cfg pc
      iprop(z.own cpu ∗ block (newPage b r a) 4096 (fun _ => 0)) rows dest
      iprop(w.own cpu ∗ block (newPage b r a) 4096 (fun _ => 0))) :
    Binary.path phys K cpu cfg pc iprop(z.own cpu ∗ expandedPages b real r a word)
      rows dest iprop(w.own cpu ∗ expandedPages b real r a word) := by
  unfold expandedPages pair
  apply (path.frame iprop(block (a+4096) 4096 (extended b r a word) ∗
    otherPages b real r a)).consequence
  · iintro ⟨Hz,⟨Hp,Hc⟩,Ho⟩
    iframe Hz Hc Hp Ho
  iintro ⟨⟨Hw,Hc⟩,Hp,Ho⟩
  iframe Hw Hp Hc Ho

end M0.Runtime.Kspace.Table.Boot.Linear
