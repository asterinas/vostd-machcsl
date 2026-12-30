import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Spec
import M0.Runtime.Kspace.Table.Boot.Linear.LeafInput

/-! Re-enter the mapper, check the first unused slot and then read
it again in replace_cur_entry. Both loads use the same owned page.
The count carried by the live descriptor supplies the old halfword. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

structure Call (img : Image) (b : BootConfig) (s w y : State) (r : FreeRAM)
    (a word : PAddr) (i : Nat) : Prop where
  cursor : TailCursor b w.mem r a (pos b i)
  gp : w.regs.get 3 = KA.cpuLocal
  state : TailState img b y.mem r a word (BitVec.ofNat 16 i)
  saved : DirectMap.Enter.Saved cursorDepth s.regs w.mem
  branch : ∃ v, SlotBranch v w
  visit : SlotVisit w y (tailPage b) (pos b i) i
  input : PTE.Vacant.Ready b y (tailFrame b r a) cursorDepth (tailPage b)
    0 (BitVec.ofNat 16 i) (pos b i) i (direct (pos b i))

theorem Call.make (p : Plan b) (live : Live img b w.mem r a word i)
    (saved : DirectMap.Enter.Saved cursorDepth s.regs w.mem)
    (req : DirectMap.Enter.RequestFor w.mem cursorDepth (tailPage b) (pos b i))
    (space : Walk.StackSpace w.mem) (gp : w.regs.get 3 = KA.cpuLocal) (call : SlotBranch v w)
    (visit : SlotVisit w y (tailPage b) (pos b i) i) :
    Call img b s w y r a word i := by
  have edit := PTE.Return.visitWrites cursorRoom (by decide +kernel) visit
  have after := live.below p edit (by decide +kernel)
  have input := replaceInput call live.cursor.guard live.cursor.fields.level space live.state.frame
  exact ⟨live.cursor,gp,after.state,saved,⟨_,call⟩,visit,vacantInput call input visit
    (requestKeep req edit (by decide +kernel)) after.state.frame after.state.level after.state.count⟩

theorem Call.insert (h : Call img b s w y r a word i) (small : Cursor.wide b.limit = false)
    (hi : i < slots b) :
    Install.Insert.Ready b y (tailFrame b r a) (tailPage b) (pos b i) word i (BitVec.ofNat 16 i) :=
  ⟨h.input,h.state.isa,(fits small (Nat.le_of_lt hi)).guard,h.cursor.region,Nat.lt_trans hi (bound b)⟩

def callRows := (DirectMap.Enter.rows ++ mediumRows) ++ Replace.rows

theorem callIncluded : callRows ⊆ rows := by
  intro site hit
  rcases List.mem_append.mp hit with early | call
  · rcases List.mem_append.mp early with start | check
    · simp only [rows,inspectRows,List.mem_append,start,true_or,or_true]
    exact mediumIncluded check
  exact leafRowsIncluded call

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem visit (h : Ready img b s r a word i) (hi : i < slots b) :
    ∃ w y, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (pc b i)
      iprop(s.own cpu ∗ block (tailFrame b r a) 4096 (table b word i)) callRows KA.pteReplace
      iprop(y.own cpu ∗ block (tailFrame b r a) 4096 (table b word i)) ∧
      Call img b s w y r a word i := by
  have base := Cursor.Range.ofPlan p cov
  have le := Nat.le_of_lt hi
  obtain ⟨ne,eq⟩ := more base hi
  have access := Tree.access cpu hc b rsw
  have ok := h.enter base le ne eq (by unfold tailPage; split <;> decide +kernel)
  obtain ⟨z,beginPath,out⟩ := DirectMap.Enter.runFor cpu hc image access ok
  rw [DirectMap.Enter.targetFor_same] at beginPath
  have live := h.toLive.below p out.writes (by decide +kernel)
  have ready : Check.ReadyFor z (tailPage b) cursorDepth := ⟨out.cursor,out.tag,out.factor,out.bias⟩
  have idx := index base le
  have size := Nat.lt_trans hi (bound b)
  have empty : Table.Enter.selected (table b word i) i = 0 := by
    rw [slot,ite_eq_right (Nat.lt_irrefl i)]
  obtain ⟨w,read,v,test,call⟩ := inspectVacant cpu hc image access ram ready out.stack out.arg
    live.cursor.guard live.state.frame live.cursor.region idx size _ empty
  have same := call.mem.trans test.mem
  have space : Walk.StackSpace z.mem := out.space
  have saved := out.saved
  have req := out.request
  rw [← same] at live space saved req
  have input := replaceInput call live.cursor.guard live.cursor.fields.level space live.state.frame
  obtain ⟨y,path,seen⟩ := Replace.atLevel cpu hc image access ram
    input live.cursor.region (table b word i) idx size
  rw [empty] at seen
  rw [pc,Loop.targetPC,ite_eq_right ne]
  have gp := call.gp.trans ((test.keeps 3 (by decide)).trans ((out.keeps 3 (by decide)).trans h.gp))
  exact ⟨w,y,((beginPath.frame _).append read).append path,Call.make p live saved req space gp call seen⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
