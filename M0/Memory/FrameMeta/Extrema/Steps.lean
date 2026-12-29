import M0.Memory.FrameMeta.Extrema.Spec
import M0.Memory.FrameMeta.Sites

/-! Tag classification on the two actual instruction sequences. Both use
an unsigned comparison before the shift, so tags above six bypass it. -/
namespace M0.FrameMeta.Extrema
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize M0.Runtime
open M0.FrameMeta.Sites
set_option maxRecDepth 32768
set_option maxHeartbeats 3800000

def Pass.test : Pass → List Site | .low => testLo | .high => testHi
def Pass.mask : Pass → List Site | .low => maskLo | .high => maskHi
def Pass.cmp : Pass → List Site | .low => compareLo | .high => compareHi
def Pass.advance : Pass → List Site | .low => nextLo | .high => nextHi
def Pass.entry : Pass → PAddr | .low => (rv_pc% KA.frameMeta [377]) | .high => (rv_pc% KA.frameMeta [409])
def Pass.checkPC : Pass → PAddr | .low => (rv_pc% KA.frameMeta [382]) | .high => (rv_pc% KA.frameMeta [414])
def Pass.advancePC : Pass → PAddr | .low => (rv_pc% KA.frameMeta [375]) | .high => (rv_pc% KA.frameMeta [407])
def Pass.finish : Pass → PAddr | .low => (rv_pc% KA.frameMeta [49]) | .high => (rv_pc% KA.frameMeta [70])
def Pass.tmp : Pass → Reg | .low => 17 | .high => 15
variable {bank : RamBank} {m : Memory} {r : RegMap} {i : Site} {ops : List Site}
    {pc p endPtr : PAddr} {a : Pass} {lo hi : Nat} {x : Region}

theorem readAt (op : Load) (d rs : Reg) (k : BitVec 12) (va npc : PAddr)
    {w : BitVec (8*op.width)} (field : Field bank m va op.width w) (he : effective r rs k = va)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load op d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (reg : d ≠ 0 := by decide) :
    Early.run pc ⟨r,m⟩ (i::ops) bank =
      Early.run npc ⟨r.set d (op.extend w),m⟩ ops bank := by
  rw [Early.run,ite_eq_left hp,ha,hn,Allocation.load he rfl field.legal field.value reg,Option.bind_some]

theorem branch (op : bop) (rs rt : Reg) (imm : BitVec 13) (dest fall : PAddr) (take : Bool)
    (cond : bcond op (r.get rs) (r.get rt) = take)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .core (.simple (.branch op rs rt imm)) := by kernel_rfl)
    (hd : rs ≠ 0 := by decide)
    (hal : (pc + BitVec.signExtend 64 imm).toNat % 2 = 0 := by decide +kernel)
    (ht : pc + BitVec.signExtend 64 imm = dest := by kernel_rfl)
    (hn : i.row.npc i.pc = fall := by kernel_rfl) :
    Early.run pc ⟨r,m⟩ [i] bank = some ((if take then dest else fall),⟨r,m⟩) := by
  subst pc dest
  simp only [Early.run,ite_true,ha,Act.run,Action.compute,computeSimple,
    ite_eq_left (And.intro hd hal),withWord_eq,cond,hn,Option.map_some,Option.bind_some]

def large (t : BitVec 8) := bcond .BLTU 6 (BitVec.setWidth 64 t)
def shifted (t : BitVec 8) : PAddr :=
  0x4b#64 >>> Sail.BitVec.extractLsb (BitVec.setWidth 64 t) 5 0
def bit (t : BitVec 8) := applyWord (· &&& ·) (shifted t) 1

theorem filter (t : BitVec 8) :
    tracked t = (large t || !(bcond .BNE (bit t) 0)) := by
  have ok : ∀ j : Fin 256, let tag := BitVec.ofNat 8 j.val
      tracked tag = (large tag || !(bcond .BNE (bit tag) 0)) := by decide +kernel
  simpa using ok ⟨t.toNat,t.isLt⟩

def Pass.probe (a : Pass) (t : BitVec 8) :=
  if large t then a.test else a.test ++ a.mask

def Pass.visit (a : Pass) (x : Region) :=
  if tracked x.tag then a.probe x.tag ++ (a.cmp ++ a.advance)
  else a.probe x.tag ++ a.advance

def Pass.code (a : Pass) : Loop :=
  ⟨a.entry,a.finish,a.test ++ (a.mask ++ (a.cmp ++ a.advance)),a.visit⟩

def tagged (a : Pass) (r : RegMap) (t : BitVec 8) := r.set a.tmp (BitVec.setWidth 64 t)
def masked (a : Pass) (r : RegMap) (t : BitVec 8) :=
  ((tagged a r t).set a.tmp (shifted t)).set a.tmp (bit t)

theorem test (row : Row bank m p x) (v : Live a r p endPtr lo hi) :
    Early.run a.entry ⟨r,m⟩ a.test bank =
      some ((if large x.tag then a.checkPC else a.entry+8),⟨tagged a r x.tag,m⟩) := by
  cases a with
  | low =>
    obtain ⟨_,cur,_,cap,_⟩ := v
    unfold Pass.test testLo
    rw [readAt .lbu 17 13 0 p (rv_pc% KA.frameMeta [378]) row.tag
      (by rw [effective,cur]; exact BitVec.add_zero _)]
    exact branch .BLTU 15 17 16 _ _ _ (by change bcond .BLTU (r.get 15) _ = _; rw [cap]; rfl)
  | high =>
    obtain ⟨_,cur,_,cap,_,_⟩ := v
    unfold Pass.test testHi
    rw [readAt .lbu 15 11 0 p (rv_pc% KA.frameMeta [410]) row.tag
      (by rw [effective,cur]; exact BitVec.add_zero _)]
    exact branch .BLTU 13 15 12 _ _ _ (by change bcond .BLTU (r.get 13) _ = _; rw [cap]; rfl)

theorem maskStep (v : Live a r p endPtr lo hi) (t : BitVec 8) (m : Memory) (bank : RamBank) :
    Early.run (a.entry+8) ⟨tagged a r t,m⟩ a.mask bank =
      some ((if bcond .BNE (bit t) 0 then a.advancePC else a.checkPC),⟨masked a r t,m⟩) := by
  cases a with
  | low =>
    have sel : r.get 16 = 0x4b := v.2.2.2.2
    let u := r.get 16 >>> Sail.BitVec.extractLsb (BitVec.setWidth 64 t) 5 0
    change Early.run (rv_pc% KA.frameMeta [381])
      ⟨((tagged .low r t).set 17 u).set 17 (applyWord (· &&& ·) u 1),m⟩ (maskLo.drop 2) bank = _
    unfold u
    rw [sel]
    exact branch .BNE 17 0 0x1fea _ _ _ rfl
  | high =>
    have sel : r.get 14 = 0x4b := v.2.2.2.2.1
    let u := r.get 14 >>> Sail.BitVec.extractLsb (BitVec.setWidth 64 t) 5 0
    change Early.run (rv_pc% KA.frameMeta [413])
      ⟨((tagged .high r t).set 15 u).set 15 (applyWord (· &&& ·) u 1),m⟩ (maskHi.drop 2) bank = _
    unfold u
    rw [sel]
    exact branch .BNE 15 0 0x1fec _ _ _ rfl

theorem tagPath (row : Row bank m p x) (v : Live a r p endPtr lo hi) :
    ∃ q, a.probe x.tag ⊆ a.test ++ a.mask ∧ Saved r q ∧ Live a q p endPtr lo hi ∧
      Early.run a.entry ⟨r,m⟩ (a.probe x.tag) bank =
        some ((if tracked x.tag then a.checkPC else a.advancePC),⟨q,m⟩) := by
  have first := test row v
  rw [filter,Pass.probe]
  cases ht : large x.tag with
  | true =>
    rw [ite_eq_left ht] at first
    refine ⟨_,List.subset_append_left ..,?_,?_,first⟩
    · intro j hj
      have ne : j ≠ a.tmp := by
        intro e
        rw [e] at hj
        cases a <;> exact absurd hj (by decide)
      simp only [tagged,RegMap.get,RegMap.set,ite_eq_right ne]
    · cases a <;> exact v
  | false =>
    rw [ite_eq_right (by simp [ht])] at first
    have rest := maskStep v x.tag m bank
    have both := run_chain first rest
    cases he : bcond .BNE (bit x.tag) 0 <;> rw [he] at both <;>
      refine ⟨_,List.Subset.refl _,?_,?_,both⟩
    all_goals
      first
      | cases a <;> exact v
      | intro j hj
        have ne : j ≠ a.tmp := by
          intro e
          rw [e] at hj
          cases a <;> exact absurd hj (by decide)
        simp only [masked,tagged,RegMap.get,RegMap.set,ite_eq_right ne]

end M0.FrameMeta.Extrema
