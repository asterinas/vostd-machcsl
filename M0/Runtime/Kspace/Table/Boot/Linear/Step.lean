import M0.Runtime.Kspace.Table.Boot.Install.GP
import M0.Runtime.Kspace.Table.Boot.Linear.Proof

/-! Execute one complete nonzero-offset, same-level insertion. The
caller supplies a single live child page. Both reads inspect slot i
in that very page and the store returns it with one more leaf. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {origin : Memory} {gp : PAddr} {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (small : Cursor.wide b.limit = false)
include hc image p cov ram small

theorem step (h : Ready origin b s a word i gp) (hi : i < count b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(s.own cpu ∗ block (a+4096) 4096 (table word i)) rows DirectMap.returnPC
      iprop(∃ t : State, ⌜Ready origin b t a word (i+1) gp ∧ savedBounds t = savedBounds s⌝ ∗
        t.own cpu ∗ block (a+4096) 4096 (table word (i+1))) := by
  have access := Tree.access cpu hc b rsw
  have base := Cursor.Range.ofPlan p cov
  obtain ⟨src,start,sent⟩ := DirectMap.Loop.run cpu hc image access h.loop
    (range base (Nat.le_of_lt hi))
  rw [Loop.targetPC,ite_eq_right (more hi)] at start
  rw [Loop.Post,ite_eq_right (more hi)] at sent
  have live := h.live.sent p sent
  have input := live.enter base small hi sent
  obtain ⟨u,call,enter⟩ := DirectMap.Enter.run cpu hc image access input
  have check : Check.Ready u b.limit cursorDepth :=
    ⟨enter.cursor,enter.level,enter.factor,enter.bias⟩
  have valid : Table.Enter.selected (table word i) i &&& 1 = 0 := by
    rw [slot,ite_eq_right (Nat.lt_irrefl i)]
    rfl
  obtain ⟨pre,read,test⟩ := Check.pageRunAt (present := false) cpu hc image access ram
    check enter.object live.held.frame live.region (table word i)
    (index base small (Nat.le_of_lt hi)) (Nat.lt_trans hi (count_lt small)) valid
  have args : Branch.Ready pre (DirectMap.Enter.sp cursorDepth)
      (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth + 208) :=
    ⟨(test.keeps 2 (by decide)).trans enter.stack,(test.keeps 8 (by decide)).trans enter.cursor,
      (test.keeps 9 (by decide)).trans enter.arg⟩
  obtain ⟨v,path,branch⟩ := Branch.runAt cpu hc image access false args
  have same := branch.mem.trans test.mem
  have replace := live.install p base small hi enter same branch
  have inspected := (((start.append call).frame _).append read).append (path.frame _)
  apply inspected.append
  apply (Install.run (rsw := rsw) cpu hc image p cov ram replace).bind
    (own := fun t : State => iprop(t.own cpu ∗ block (a+4096) 4096
      (Install.page (table word i) i (offset i) word)))
  intro t post
  have ra : src.regs.get 1 = DirectMap.returnPC := by
    obtain ⟨_,_,_,_,out⟩ := sent
    exact out.ra
  obtain ⟨z,back,fin⟩ := Install.finish cpu hc image access p live.held.frame post enter same
    input.stack ra small branch
  rw [show table word (i+1) = Install.page (table word i) i (offset i) word by rfl]
  apply (back.frame _).consequence .rfl
  iintro H
  iexists z
  iframe H
  ipureintro
  refine ⟨?_,(boundsRestored (fin.fields ra).2.2.2.1).trans sent.saved⟩
  apply live.next p base small hi sent enter same post fin
  rw [fin.gp post,branch.gp,test.keeps 3 (by decide),enter.keeps 3 (by decide),sent.gp,h.gp]

end M0.Runtime.Kspace.Table.Boot.Linear
