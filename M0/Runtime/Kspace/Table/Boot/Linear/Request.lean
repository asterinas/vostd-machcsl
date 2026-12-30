import M0.Runtime.Kspace.Table.Boot.Linear.Down
import M0.Runtime.Kspace.Table.Boot.Linear.Leaf
import M0.Runtime.Kspace.Table.Boot.Linear.Prepare

/-! A 2 MiB or 4 KiB remainder visits the first unused slot of the
same 1 GiB table. The allocation decision consumes the real parent
level, the old entry bytes, and the caller's current guard. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {origin : Memory} {b : BootConfig} {s t u : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def requestRows := (Down.rows ++ Vacancy.rows) ++ AllocEntry.decisionRows

/-- At the allocation arm the lower-level table has yet to be obtained.
Keep the saved frame, including the return into the mapping loop. -/
structure Requested (origin : Memory) (b : BootConfig) (s t : State) (a word : PAddr) : Prop where
  live : Live origin b t.mem a word (count b)
  trace : ∃ u v, Down.Post s u (a+4096) cursorDepth b.limit (count b) ∧
    Vacancy.Post u v entrySP (Check.guardVA b.limit cursorDepth) (count b) 0 ∧
    AllocEntry.Indirect b v (a+4096) callDepth entrySP (parentRef b) 0 3 ∧
    t = candidate b a v

theorem Requested.fields (h : Requested origin b s t a word) :
    t.regs.get 2 = Stack.addr callDepth ∧ t.regs.get 8 = entrySP ∧
    t.regs.get 20 = parentRef b ∧ t.regs.get 21 = 3 ∧ t.regs.get 10 = 0 ∧
    t.regs.get 11 = Stack.addr cursorDepth + 327 ∧ t.regs.get 12 = Cursor.location ∧
    t.regs.get 1 = Vacancy.resumePC ∧ Walk.StackSpace t.mem := by
  obtain ⟨u,v,down,entry,input,rfl⟩ := h.trace
  exact ⟨rfl,rfl,rfl,rfl,rfl,entry.token.trans down.token,entry.location.trans down.location,
    entry.ra,fun hit => (input.room.writes v).has (input.space hit)⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem request (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Enter.anotherPC
      iprop(t.own cpu ∗ pages b real r a word) requestRows AllocEntry.allocatePC
      iprop(z.own cpu ∗ pages b real r a word) ∧ Requested s.mem b t z a word := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,locate,down⟩ := Down.run cpu hc image access
    (h.down (Cursor.Range.ofPlan p cov) small rest)
  obtain ⟨stack,space,_,_,live⟩ := h.afterDown rest down
  have ready : Vacancy.Ready u (a+4096) entrySP (Check.guardVA b.limit cursorDepth) (count b) :=
    ⟨stack,down.address,down.guard,down.index,callRoom.frame,space,down.bound⟩
  have empty := unused (b := b) word (Nat.le_refl (count b))
  obtain ⟨v,call,entry⟩ := Vacancy.run (f := table word (count b)) cpu hc image access ram
    ready live.region (by rw [empty]; rfl)
  rw [empty] at entry
  obtain ⟨input,after⟩ := live.indirect p small space entry
  have decidePath := AllocEntry.decision (rsw := rsw) cpu hc image p cov ram input
    (by decide) rfl
  refine ⟨candidate b a v,?_,after,u,v,down,entry,input,rfl⟩
  let page := block (GF := GF) (a+4096) 4096 (table word (count b))
  have used := ((locate.frame page).append call).append (decidePath.frame page)
  unfold pages candidate
  apply (used.frame iprop(block a 4096 (result b r a).page ∗
    Cursor.Pages.other real (result b r a).cache (a+4096))).consequence
  · iintro ⟨Ht,Hroot,Hchild,Hrest⟩
    iframe Ht Hchild Hroot Hrest
  iintro ⟨⟨Hz,Hchild⟩,Hroot,Hrest⟩
  iframe Hz Hroot Hchild Hrest

end M0.Runtime.Kspace.Table.Boot.Linear
