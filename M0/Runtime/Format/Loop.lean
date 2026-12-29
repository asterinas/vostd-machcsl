import M0.Code.Advance
import M0.Runtime.Format.Rules
import M0.Runtime.WriteStr.Spec
import M0.Runtime.Allocation.Checks
import M0.Runtime.ReserveCode

/-! Verify the loop following a console call on a variable nonempty
slice. The cursor must only hit the end pointer after the last byte.
Both firmware return values are arbitrary. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped FrameMeta

set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

def advancePC := rv_next% requestPC [1]
def returnPC := rv_pc% KA.fmtWrite [35]
def advance : List Site := rv_sites% KA.formatSnapshot [advancePC,rv_next% writerPC [10]]
def again : List Site := rv_sites% KA.formatSnapshot [rv_next% writerPC [10],rv_next% writerPC [11]] ++
  rv_sites% KA.formatSnapshot [rv_next% writerPC [6],requestPC]
def done : List Site := rv_sites% KA.formatSnapshot [rv_next% writerPC [10],rv_next% writerPC [13]]
def service : Switch.Code := [(requestPC,Sbi.call)]
def code := service ++ (Early.code (advance ++ again) ++ Early.code (advance ++ done))

def empty : List Site := rv_sites% KA.formatSnapshot [writerPC,rv_next% writerPC [1]] ++
  rv_sites% KA.formatSnapshot [rv_next% writerPC [11],rv_next% writerPC [13]]

variable {dest pos limit : PAddr} {byte x : BitVec 8} {r : RegMap} {m : Memory} {bank : RamBank}

theorem increment (live : Live dest r pos limit byte) (err val : PAddr) :
    Early.run advancePC (Early.State.mk (Sbi.resultRegs r err val) m) advance bank =
      some ((rv_next% writerPC [10]),Early.State.mk (updated r pos err val) m) := by
  let q := Sbi.resultRegs r err val
  let a := applyWord (· + ·) (q.get 13) 1
  have cur : q.get 13 = pos := live.cursor
  change some ((rv_next% writerPC [10]),Early.State.mk ((q.set 10 a).set 13 (applyWord (· + ·) 0 a)) m) = _
  unfold a
  rw [applyWord_eq,cur,applyWord_eq]
  have add : (0 : PAddr) + (pos+1) = pos+1 := BitVec.zero_add _
  rw [add]; rfl

private theorem updated_live (live : Live dest r pos limit byte) (err val : PAddr) :
    (updated r pos err val).get 10 = pos+1 ∧ (updated r pos err val).get 12 = limit ∧
    (updated r pos err val).get 13 = pos+1 := ⟨rfl,live.bound,rfl⟩

theorem loopStep (live : Live dest r pos limit byte) (err val : PAddr)
    (ne : pos+1 ≠ limit) (legalByte : legal (pos+1) 1 bank = true)
    (word : Report.Word m (physical (pos+1)) 1 x) :
    let t := (updated r pos err val).set 10 (BitVec.setWidth 64 x)
    Early.run advancePC (Early.State.mk (Sbi.resultRegs r err val) m) (advance ++ again)
        bank = some (requestPC,Early.State.mk t m) ∧ Live dest t (pos+1) limit x := by
  refine ⟨chain (increment live err val) ?_,live.link,live.selector,live.extension,rfl,live.bound,rfl⟩
  obtain ⟨a,b,c⟩ := updated_live live err val
  have take : bcond .BNE ((updated r pos err val).get 10) ((updated r pos err val).get 12) = true := by
    rw [bcond,a,b]
    exact bne_iff_ne.mpr ne
  have branch : Early.run (rv_next% writerPC [10]) ⟨updated r pos err val,m⟩ [again[0]] bank =
      some ((rv_next% writerPC [6]),⟨updated r pos err val,m⟩) := by
    rw [Early.run,ite_eq_left (by kernel_rfl)]
    have step := Allocation.branchTaken (pc := (rv_next% writerPC [10])) (npc := (rv_next% writerPC [11]))
      (cond := .BNE) (k := 0x1ff2) (dest := (rv_next% writerPC [6])) (bank := bank) (m := m) take
    exact congrArg (fun y => y.bind fun q => Early.run q.1 q.2 [] bank) step
  have readByte := Allocation.load (op := .lbu) (r := updated r pos err val) (d := 10)
    (rs := 13) (k := 0) (pc := (rv_next% writerPC [6])) (npc := requestPC) (va := pos+1)
    (by rw [c]; exact BitVec.add_zero _) rfl legalByte word (by decide)
  apply run_chain branch (ys := [again[1]])
  rw [Early.run,ite_eq_left (by kernel_rfl)]
  exact congrArg (fun y => y.bind fun q => Early.run q.1 q.2 [] bank) readByte

theorem lastStep (live : Live dest r pos limit byte) (err val : PAddr) (last : pos+1 = limit) :
    Early.run advancePC (Early.State.mk (Sbi.resultRegs r err val) m) (advance ++ done)
        bank = some (dest,Early.State.mk (sent r limit val) m) := by
  apply chain (increment live err val)
  obtain ⟨a,b,_⟩ := updated_live live err val
  have skip : bcond .BNE ((updated r pos err val).get 10) ((updated r pos err val).get 12) = false := by
    rw [bcond,a,b,last]; simp
  have branch : Early.run (rv_next% writerPC [10]) ⟨updated r pos err val,m⟩ [done[0]] bank =
      some ((rv_next% writerPC [11]),⟨updated r pos err val,m⟩) := by
    have step := Allocation.branch (pc := (rv_next% writerPC [10])) (npc := (rv_next% writerPC [11]))
      (cond := .BNE) (k := 0x1ff2) (bank := bank) (m := m) skip
    rw [Early.run,ite_eq_left (by kernel_rfl)]
    exact congrArg (fun y => y.bind fun q => Early.run q.1 q.2 [] bank) step
  apply run_chain branch (ys := done.drop 1)
  have eq : ((updated r pos err val).set 10 0) = sent r limit val := by
    subst limit
    funext i
    simp only [updated,Sbi.resultRegs,sent,RegMap.set]
    split <;> simp_all
  change Early.run (rv_next% writerPC [12]) ⟨(updated r pos err val).set 10 0,m⟩ (done.drop 2) bank = _
  rw [eq]
  have target : withWord ((sent r limit val).get 1) (fun x => jumpPc (x + 0#64)) = dest := live.link
  rw [← target]
  show Early.run _ _ _ _ = some _
  kernel_rfl

end M0.Runtime.Format.Console
