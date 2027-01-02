import M0.Runtime.Kspace.Table.Boot.Install.Series.Stride
import M0.Runtime.Kspace.Table.DirectMap.Enter.Link

/-! A nonfinal loop test supplies the next mapping request. Because
the current page is still active there is no intervening allocation. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

variable {q : Request}

variable {src : State}

theorem After.input (h : After b q t i) (ok : Valid q) (some : 0 < i) (more : i < q.steps) :
    DirectMap.Enter.CursorInput t cursorDepth (q.target i) (q.address i) q.stop
      q.page q.page q.lock q.exec := by
  obtain ⟨_,iter⟩ := h.iterated
  obtain ⟨_,_,sent,_⟩ := (iter.again (ok.more more).1).trace
  rw [ok.selected more] at sent
  have fields := h.fields
  rw [ok.level some more] at fields
  obtain ⟨forward,fit,_⟩ := ok.range more
  exact ⟨cursorRoom,by decide +kernel,sent.space,sent.stack,sent.cursor,sent.arg,
    ⟨sent.present,sent.level,by rw [← q.attributes]; exact sent.flags,sent.kind,sent.address⟩,fields,forward,fit,ok.bound⟩

abbrev Entered (q : Request) (t u : State) (i : Nat) :=
  DirectMap.Enter.CursorPost t u cursorDepth (q.target i) (q.address i)
    q.stop q.page q.page q.lock q.exec

theorem retain (b : BootConfig) (post : Entered q t u i) :
    Preserved b q t.mem u.mem :=
  (Preserved.refl ..).stack post.writes (.inl (by decide +kernel)) (by decide +kernel)

theorem entered (before : Prepared b q s k) (h : After b q t i)
    (carried : Preserved b q s.mem t.mem) (p : Plan b) (ok : Valid q)
    (some : 0 < i) (more : i < q.steps) (post : Entered q t u i) :
    Prepared b q u i := by
  have old := before.ready
  have frame := old.frame
  have effects := carried.trans (retain b post)
  have top := frame.afterDataAt p 0 (by decide)
  have count := post.writes.keep h.count (.inl (Nat.le_trans (by decide +kernel) top))
  obtain ⟨lo,_,eq,_⟩ := guardBounds q.page
  have active := h.active
  rw [ite_eq_right (ok.stay some more)] at active
  have low : (physical (DirectMap.Enter.sp cursorDepth)).toNat + 160 ≤
      (physical cursorBase).toNat := by decide +kernel
  have guard : Check.Guard u.mem q.node cursorDepth q.page (q.address i) :=
    ⟨⟨active.1,post.writes.keep active.2 (.inl (Nat.le_trans low lo))⟩,
      ⟨h.ptr.1,post.writes.keep h.ptr.2 (.inl (Nat.le_trans low (Nat.le_trans lo
        (Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_of_eq eq)))))⟩,post.fields.start⟩
  obtain ⟨prev,iter⟩ := h.iterated
  obtain ⟨index,bound⟩ := ok.index more
  exact ⟨⟨⟨post.cursor,post.tag,post.factor,post.bias⟩,post.stack,post.arg,guard,post.fields.level,
    frame,old.region,index,bound,post.space,post.request,effects.rank p frame old.rank,
    count,effects.isa p frame old.isa,(ok.range more).2.2⟩,
    ⟨t,prev,iter.again (ok.more more).1,post.saved⟩,post.fields.stop,post.fields.current,
    (post.keeps 3 (by decide)).trans h.gp⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
include hc image p

theorem enter (before : Prepared b q s k) (h : After b q t i)
    (carried : Preserved b q s.mem t.mem) (ok : Valid q)
    (some : 0 < i) (more : i < q.steps) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (q.pc i)
      (t.own cpu) DirectMap.Enter.rows Check.entry (u.own cpu) ∧
      Prepared b q u i ∧ Preserved b q t.mem u.mem ∧
      DirectMap.Enter.Saved cursorDepth t.regs u.mem := by
  obtain ⟨u,path,out⟩ := DirectMap.Enter.runCursor cpu hc image (Tree.access cpu hc b rsw)
    (h.input ok some more)
  rw [(ok.more more).2]
  rw [DirectMap.Enter.targetFor_same] at path
  exact ⟨u,path,entered before h carried p ok some more out,retain b out,out.saved⟩

end M0.Runtime.Kspace.Table.Boot.Install.Series
