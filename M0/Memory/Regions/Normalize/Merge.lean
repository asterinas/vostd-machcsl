import M0.Memory.Regions.Normalize.Spec
import M0.Memory.Regions.Normalize.MergeSites
import MachCSL.URunRW

/-! Encode the six disjoint regions of the selected boot and the
arguments to the final return-value copy. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def layoutFor (b : BootConfig) := RegionLayout.ofBoot b KA.linked.physBase.toNat kernelBytes.toNat
def linkedRegions := layoutFor bootConfig
def kernelEnd := BitVec.ofNat 64 linkedRegions.kernelEnd
def dtbEnd := BitVec.ofNat 64 linkedRegions.dtbEnd

def expected := linkedRegions.regions

def encodes (xs : Bytes) (rs : List Region) : Prop :=
  read xs 0x3000 8 = BitVec.ofNat 64 rs.length ∧
    ∀ (i : Nat) (hi : i < rs.length), rs[i].atOffset xs (i * 24)

namespace Merge

def work (xs dst : Bytes) : Memory :=
  [⟨phys tmp, 0x3008, xs⟩, ⟨phys destination, 0x3000, dst⟩]

def startFor (b : BootConfig) (r : RegMap) (xs dst : Bytes) : State :=
  ⟨Reserved.update r (liveFor b), work xs (seedFor b dst (pageUp kernelBytes) (pageUp b.blobBytes))⟩

def program := replay all indices
def rows := code all.flatten

theorem counts : program.length = 863 ∧ rows.length = 165 := by decide +kernel

def ready (r : RegMap) : Prop :=
  r.get 1 = afterMerge ∧ r.get 2 = sp ∧ r.get 10 = Collect.output ∧
  r.get 11 = tmp ∧ r.get 12 = 0x3008

variable (r : RegMap) (xs dst : Bytes)

def clone (r : RegMap) (off : Nat) :=
  (r.set 11 (tmp + BitVec.ofNat 64 off)).set 14 (tmp + BitVec.ofNat 64 (off+16))

def regsAfter (r : RegMap) (xs : Bytes) (off : Nat) :=
  ((r.set 5 (Early.read xs off 8)).set 6 (Early.read xs (off+8) 8)).set 7 (Early.read xs (off+16) 8)

def update3 (xs : Bytes) (off : Nat) :=
  let a := write xs off 8 (Early.read xs off 8)
  let b := write a (off+8) 8 (Early.read xs (off+8) 8)
  write b (off+16) 8 (Early.read xs (off+16) 8)

def moves := b34.take 6

theorem update3_eq (xs : Bytes) (off : Nat) : update3 xs off = xs := by
  simp only [update3, write_same]

def offsets := [24,48,72,96,120]

theorem run_ld {i : Site} {ops : List Site} {pc : Addr} {r : RegMap} {a : Addr}
    {n : Nat} {xs : Bytes} {m : Memory} (d rs : Reg) (k : BitVec 12)
    (va npc : Addr) (off : Nat)
    (hp : pc = i.pc) (ha : i.act = .load .ld d rs k) (hn : i.row.npc i.pc = npc)
    (he : effective r rs k = va) (hd : d ≠ 0#5) (hl : legal va 8 = true)
    (hc : (Span.mk a n (fun _ => 0)).covers (physical va) 8 = true)
    (ho : (Span.mk a n (fun _ => 0)).offset (physical va) = off) :
    Early.run pc ⟨r, ⟨a, n, xs⟩ :: m⟩ (i :: ops) =
      Early.run npc ⟨r.set d (read xs off 8), ⟨a,n,xs⟩ :: m⟩ ops := by
  change (Span.mk a n xs).covers (physical va) 8 = true at hc
  change (Span.mk a n xs).offset (physical va) = off at ho
  unfold effective at he
  rw [Early.run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Load.run, Load.width, withWord_eq, applyWord_eq, he, bne_iff_ne, hl,
    Bool.and_true, ite_true, access, hc, Span.set, Span.read, ho, Option.map_some]
  rw [ite_eq_left hd]
  rfl

theorem self_copy (off : Nat) (hoff : off ∈ offsets)
    (ha : r.get 11 = tmp + BitVec.ofNat 64 off)
    (hb : r.get 14 = tmp + BitVec.ofNat 64 (off+16)) :
    Early.run (base + 0x366) ⟨r, work xs dst⟩ moves =
      some (base + 0x37e, ⟨regsAfter r xs off, work xs dst⟩) := by
  have h :
      let q := clone r off
      Early.run (base + 0x366) ⟨q, work xs dst⟩ moves =
        some (base + 0x37e, ⟨regsAfter q xs off, work (update3 xs off) dst⟩) := by
    dsimp only
    let ok (i : Nat) :=
      let va := tmp + BitVec.ofNat 64 i
      let s := Span.mk (phys tmp) 0x3008 (fun _ => 0)
      legal va 8 = true ∧ s.covers (physical va) 8 = true ∧ s.offset (physical va) = i
    have h : ok (off + 0) ∧ ok (off + 8) ∧ ok (off + 16) := by
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with h | h | h | h | h <;> subst off <;> unfold ok <;> decide +kernel
    obtain ⟨h0,h1,h2⟩ := h
    unfold work
    simp only [moves, b34, List.take]
    refine (run_ld 5 14 4080 (tmp + BitVec.ofNat 64 (off + 0))
      (base + 0x36a) (off + 0) (by rfl) (by rfl) (by rfl)
      (by
        change tmp + BitVec.ofNat 64 (off+16) + BitVec.signExtend 64 (4080#12) = _
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rfl) (by decide) h0.1 h0.2.1 h0.2.2).trans ?_
    refine (run_ld 6 14 4088 (tmp + BitVec.ofNat 64 (off + 8))
      (base + 0x36e) (off + 8) (by rfl) (by rfl) (by rfl)
      (by
        change tmp + BitVec.ofNat 64 (off+16) + BitVec.signExtend 64 (4088#12) = _
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rfl) (by decide) h1.1 h1.2.1 h1.2.2).trans ?_
    refine (run_ld 7 14 0 (tmp + BitVec.ofNat 64 (off + 16))
      (base + 0x372) (off + 16) (by rfl) (by rfl) (by rfl)
      (by
        change tmp + BitVec.ofNat 64 (off+16) + BitVec.signExtend 64 (0#12) = _
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rfl) (by decide) h2.1 h2.2.1 h2.2.2).trans ?_
    refine (run_store .sd 11 5 0 (tmp + BitVec.ofNat 64 (off + 0))
      (base + 0x376) (off + 0) (by rfl) (by rfl) (by rfl)
      (by
        change tmp + BitVec.ofNat 64 off + BitVec.signExtend 64 (0#12) = _
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rfl) h0.1 h0.2.1 h0.2.2).trans ?_
    refine (run_store .sd 11 6 8 (tmp + BitVec.ofNat 64 (off + 8))
      (base + 0x37a) (off + 8) (by rfl) (by rfl) (by rfl)
      (by
        change tmp + BitVec.ofNat 64 off + BitVec.signExtend 64 (8#12) = _
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rfl) h1.1 h1.2.1 h1.2.2).trans ?_
    refine (run_store .sd 11 7 16 (tmp + BitVec.ofNat 64 (off + 16))
      (base + 0x37e) (off + 16) (by rfl) (by rfl) (by rfl)
      (by
        change tmp + BitVec.ofNat 64 off + BitVec.signExtend 64 (16#12) = _
        simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rfl) h2.1 h2.2.1 h2.2.2).trans ?_
    rfl
  dsimp only [clone] at h
  rw [set_known r _ _ ha, set_known r _ _ hb, update3_eq] at h
  exact h


/-- Preserve all register effects. If the alias or bounds checks fail,
evaluate the original six sites directly. -/
def move (pc : Addr) (s : State) (off : Nat) : Option (Addr × State) :=
  match s.mem with
  | [a,b] =>
    if off ∈ offsets ∧ checkWord pc (base + 0x366) = true ∧
       checkWord a.base (phys tmp) = true ∧ a.len = 0x3008 ∧
       checkWord b.base (phys destination) = true ∧ b.len = 0x3000 ∧
       checkWord (s.regs.get 11) (tmp + BitVec.ofNat 64 off) = true ∧
       checkWord (s.regs.get 14) (tmp + BitVec.ofNat 64 (off+16)) = true
    then some (base + 0x37e, ⟨regsAfter s.regs a.bytes off, s.mem⟩)
    else Early.run pc s moves
  | _ => Early.run pc s moves

theorem move_eq (pc : Addr) (s : State) (off : Nat) :
    move pc s off = Early.run pc s moves := by
  obtain ⟨q,m⟩ := s
  match m with
  | [⟨a,n,x⟩,⟨b,k,d⟩] =>
    simp only [move]
    split
    · rename_i h
      simp only [checkWord_eq] at h
      obtain ⟨ho,rfl,rfl,rfl,rfl,rfl,ha,hb⟩ := h
      exact (self_copy q x d off ho ha hb).symm
    rfl
  | [] | [_] | _ :: _ :: _ :: _ => rfl

def groups : List (List Site × Nat) :=
  [(program.take 765,24), ((program.drop 771).take 15,48),
   ((program.drop 792).take 15,72), ((program.drop 813).take 15,96),
   ((program.drop 834).take 15,120)]

def tail := program.drop 855

def flatten : List (List Site × Nat) → List Site
  | [] => tail
  | (ops,_) :: rest => ops ++ (moves ++ flatten rest)

def execute (pc : Addr) (s : State) : List (List Site × Nat) → Option (Addr × State)
  | [] => Early.run pc s tail
  | (ops,off) :: rest =>
    (Early.run pc s ops).bind fun p => (move p.1 p.2 off).bind fun q => execute q.1 q.2 rest

theorem execute_eq (pc : Addr) (s : State) (gs : List (List Site × Nat)) :
    execute pc s gs = Early.run pc s (flatten gs) := by
  induction gs generalizing pc s with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨ops,off⟩ := g
    rw [execute, flatten, run_append]
    cases Early.run pc s ops with
    | none => rfl
    | some p =>
      obtain ⟨a,t⟩ := p
      simp only [Option.bind_some, move_eq]
      rw [run_append]
      cases Early.run a t moves with
      | none => rfl
      | some p => exact ih p.1 p.2

theorem through (s : State) : Early.run afterCopy s program = execute afterCopy s groups := by
  rw [execute_eq, show flatten groups = program by kernel_rfl]

end Merge
end M0.Regions.Normalize
