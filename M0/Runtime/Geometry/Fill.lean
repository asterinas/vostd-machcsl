import M0.Code.Advance
import M0.Runtime.Geometry.Move

/-! The two copies of the linked region-initialization loop are
identical except for their PCs. Each pass writes only the two words
and the tag in its 24-byte slot. The loop also works when the stack
is split at an aligned doubleword boundary. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Fill
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Allocation
open M0.Runtime.Blocks M0.Regions M0.Regions.Normalize

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

inductive Loop where
  | parse | normalize

namespace Loop

def pc : Loop → Addr | .parse => Regions.fillPC | .normalize => (rv_next% base [114])
def piece : Loop → Replay.Piece | .parse => parse_memory_regions_at27 | .normalize => normalizeRegions_at114
def start : Loop → Addr | .parse => Regions.source | .normalize => buf
def last (p : Loop) := p.start + 0x3000
def exit (p : Loop) := p.pc + 0x12
def atRow (p : Loop) (i : Nat) := wordAt p.start (3 * i)
def cell (p : Loop) (i : Nat) := wordAt (phys p.start) i
def clear (p : Loop) (i : Nat) (m : Memory) :=
  let x := Allocation.put (p.cell (3 * i)) 8 0 m
  let y := Allocation.put (p.cell (3 * i+1)) 8 0 x
  Allocation.put (p.cell (3 * i+2)) 1 0 y

def Space (p : Loop) (m : Memory) := ∀ i < 1536, Has m (p.cell i) 8

theorem window (p : Loop) : Move.Window p.start 0x3000 := by cases p <;> decide +kernel

variable {b : BootConfig} {i : Nat} {r : RegMap} {m : Memory}

theorem writes (p : Loop) (hi : i < 512) (m : Memory) :
    Writes m (p.clear i m) (phys p.start) 0x3000 := by
  have bound := p.window.top
  have addr (j : Nat) (h : j < 1536) :
      (p.cell j).toNat = (phys p.start).toNat + 8*j := wordAt_eq (by omega)
  have a := addr (3 * i) (by omega)
  have c := addr (3 * i+1) (by omega)
  have d := addr (3 * i+2) (by omega)
  let x := Allocation.put (p.cell (3 * i)) 8 0 m
  let y := Allocation.put (p.cell (3 * i+1)) 8 0 x
  exact ((Writes.store m (p.cell (3 * i)) 8 0).widen (by omega) (by omega)).trans <|
    ((Writes.store x (p.cell (3 * i+1)) 8 0).widen (by omega) (by omega)).trans <|
    (Writes.store y (p.cell (3 * i+2)) 1 0).widen (by omega) (by omega)

private theorem branch (p : Loop) (r : RegMap) (m : Memory) (bank : RamBank) :
    Act.run (p.pc + 0xe) p.exit ⟨r,m⟩
        (.core (.simple (.branch .BNE 10 11 0x1ff2))) bank =
      some ((if r.get 10 != r.get 11 then p.pc else p.exit), ⟨r,m⟩) := by
  simp only [Act.run,Action.compute,computeSimple]
  rw [ite_eq_left (by cases p <;> decide +kernel),withWord_eq,withWord_eq]
  cases p <;> rfl

private theorem advance (p : Loop) (hi : i < 512) :
    p.atRow i + 24 = p.atRow (i+1) ∧
      (p.atRow (i+1) != p.last) = decide (i+1 < 512) := by
  constructor
  · rw [atRow,atRow,Nat.mul_succ,show 3 * i+3 = ((3 * i+1)+1)+1 by omega,
      wordAt_succ,wordAt_succ,wordAt_succ,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have up := p.window.2.1
  have z : p.last = wordAt p.start (3*512) := rfl
  rw [z,atRow,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,
    wordAt_eq (by omega),wordAt_eq (by omega)]
  omega

private theorem one {a : PAddr} (h : Has m a 8) : Has m a 1 := by
  obtain ⟨_,h⟩ := h
  apply hasInside (View.required h)
  unfold View.Interval.inside
  simp

theorem step (p : Loop) (plan : Plan b allowHigh) (hi : i < 512) (space : p.Space m)
    (hr : r.get 10 = p.atRow i) (he : r.get 11 = p.last) :
    program.step b.ram p.pc ⟨r,m⟩ =
      some ((if i+1 < 512 then p.pc else p.exit), ⟨r.set 10 (p.atRow (i+1)),p.clear i m⟩) := by
  have e0 : program.step b.ram p.pc ⟨r,m⟩ =
      (Act.run p.pc (p.pc+4) ⟨r,m⟩ (.store .sd 10 0 0) b.ram).bind
        (suffixRun p.piece 1 b.ram) := by cases p <;> kernel_rfl
  have e1 (u : Memory) : suffixRun p.piece 1 b.ram (p.pc+4, ⟨r,u⟩) =
      (Act.run (p.pc+4) (p.pc+8) ⟨r,u⟩ (.store .sd 10 0 8) b.ram).bind
        (suffixRun p.piece 2 b.ram) := by cases p <;> kernel_rfl
  have e2 (u : Memory) : suffixRun p.piece 2 b.ram (p.pc+8, ⟨r,u⟩) =
      (Act.run (p.pc+8) (p.pc+12) ⟨r,u⟩ (.store .sb 10 0 16) b.ram).bind
        (suffixRun p.piece 3 b.ram) := by cases p <;> kernel_rfl
  have e3 (u : Memory) : suffixRun p.piece 3 b.ram (p.pc+12, ⟨r,u⟩) =
      (Act.run (p.pc+14) p.exit ⟨r.set 10 (applyWord (· + ·) (r.get 10) 24),u⟩
        (.core (.simple (.branch .BNE 10 11 0x1ff2))) b.ram).bind (suffixRun p.piece 5 b.ram) := by
    cases p <;> kernel_rfl
  have a0 : r.get 10 + BitVec.signExtend 64 (0#12) = wordAt p.start (3 * i) := by
    rw [hr,show BitVec.signExtend 64 (0#12) = 0#64 by decide,BitVec.add_zero]; rfl
  have a1 : r.get 10 + BitVec.signExtend 64 (8#12) = wordAt p.start (3 * i+1) := by
    rw [hr,wordAt_succ]; rfl
  have a2 : r.get 10 + BitVec.signExtend 64 (16#12) = wordAt p.start (3 * i+2) := by
    rw [hr,wordAt_succ,wordAt_succ,BitVec.add_assoc]; rfl
  obtain ⟨p0,l0,_⟩ := p.window.cell (i := 3 * i) (k := 8) plan (by omega) (Or.inr rfl)
  obtain ⟨p1,l1,_⟩ := p.window.cell (i := 3 * i+1) (k := 8) plan (by omega) (Or.inr rfl)
  obtain ⟨p2,l2,_⟩ := p.window.cell (i := 3 * i+2) (k := 1) plan (by omega) (Or.inl rfl)
  let x := Allocation.put (p.cell (3 * i)) 8 0 m
  let y := Allocation.put (p.cell (3 * i+1)) 8 0 x
  have h1 : Has x (p.cell (3 * i+1)) 8 := (space _ (by omega)).put _ _ _
  have h2 : Has y (p.cell (3 * i+2)) 1 := ((one (space _ (by omega))).put _ _ _).put _ _ _
  rw [e0,store (op := .sd) (rs := 10) (rt := 0) (k := 0) a0 p0 l0
    (space (3 * i) (by omega)),Option.bind_some]
  change suffixRun p.piece 1 b.ram (p.pc+4, ⟨r,x⟩) = _
  rw [e1,store (op := .sd) (rs := 10) (rt := 0) (k := 8) a1 p1 l1 h1,Option.bind_some]
  change suffixRun p.piece 2 b.ram (p.pc+8, ⟨r,y⟩) = _
  rw [e2,store (op := .sb) (rs := 10) (rt := 0) (k := 16) a2 p2 l2 h2,Option.bind_some]
  change suffixRun p.piece 3 b.ram (p.pc+12, ⟨r,p.clear i m⟩) = _
  rw [e3,applyWord_eq,hr,(p.advance hi).1,branch,Option.bind_some]
  have hb : ((r.set 10 (p.atRow (i+1))).get 10 != (r.set 10 (p.atRow (i+1))).get 11) =
      decide (i+1 < 512) := by
    change (p.atRow (i+1) != r.get 11) = _
    rw [he,(p.advance hi).2]
  simp only [hb,decide_eq_true_eq]
  cases p <;> rfl

theorem run (p : Loop) (plan : Plan b allowHigh) (space : p.Space m)
    (hr : r.get 10 = p.start) (he : r.get 11 = p.last) (hi : i ≤ 512) :
    ∃ t : Memory, program.run b.ram p.pc ⟨r,m⟩ i =
      some ((if i < 512 then p.pc else p.exit),⟨r.set 10 (p.atRow i),t⟩) ∧
      Writes m t (phys p.start) 0x3000 := by
  induction i with
  | zero =>
    refine ⟨m,?_,.refl _ _ _⟩
    have e : p.atRow 0 = p.start := by simp [atRow,wordAt]
    rw [e,set_known _ _ _ hr]
    rfl
  | succ i ih =>
    obtain ⟨t,trace,w⟩ := ih (Nat.le_of_lt hi)
    change i < 512 at hi
    rw [ite_eq_left hi] at trace
    have body := p.step (r := r.set 10 (p.atRow i)) plan hi
      (fun j hj => w.has (space j hj)) rfl he
    rw [RegMap.set_set_same] at body
    exact ⟨_,transfer trace (first (k := 0) body rfl),w.trans (p.writes hi t)⟩

theorem complete (p : Loop) (plan : Plan b allowHigh) (space : p.Space m)
    (hr : r.get 10 = p.start) (he : r.get 11 = p.last) :
    ∃ t : Memory, program.run b.ram p.pc ⟨r,m⟩ 512 = some (p.exit,⟨r.set 10 p.last,t⟩) ∧
      Writes m t (phys p.start) 0x3000 :=
  p.run plan space hr he (Nat.le_refl _)

theorem contiguous (p : Loop) (space : View.available m ⟨(phys p.start).toNat,0x3000⟩) :
    p.Space m := by
  intro i hi
  have bound := p.window.top
  have addr : (p.cell i).toNat = (phys p.start).toNat + 8 * i := wordAt_eq (by omega)
  apply hasInside space
  simp only [View.Interval.inside]
  omega

end Loop
end M0.Runtime.Geometry.Fill
