import M0.Code.Advance
import M0.Runtime.Geometry.MergeRoute
import M0.Memory.Regions.Normalize.Align
import Batteries.Tactic.OpenPrivate

namespace M0.Runtime.Geometry.Alignment
open MachCSL M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Align M0.Runtime.Geometry.Conditions
open M0.Runtime.Geometry.Normalize
open LeanRV64D hiding word
open private M0.Runtime.Geometry.Normalize.align M0.Runtime.Geometry.Normalize.pageUp_eq from M0.Runtime.Geometry.Merge

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

/-- The boot path aligns usable RAM inward and both reserved ranges outward. -/
inductive Kind where
  | ram | image | dtb

def Kind.index : Kind → Nat | .ram => 0 | .image => 1 | .dtb => 2
def Kind.tag : Kind → BitVec 8 | .ram => 8 | .image => 4 | .dtb => 5
def Kind.row (p : Kind) (x n : Nat) : Region := ⟨word x,word n,p.tag⟩
def Kind.calc (p : Kind) :=
  normalizeRegions_at33 ++ normalizeRegions_at34 ++
  (match p with
    | .ram => normalizeRegions_at37 ++ normalizeRegions_at38
    | _ => normalizeRegions_at49 ++ normalizeRegions_at52) ++
  normalizeRegions_at57 ++ normalizeRegions_at58.take 4
def Kind.nextPC : Kind → Addr | .dtb => (rv_next% base [67]) | _ => (rv_next% base [33])

def position (i : Nat) := destination + word (i*24)
def live (i : Nat) : List (Reg × Addr) :=
  [(2,sp),(5,0xfffffffffffff001),(6,512),(8,Collect.output),(9,destination),
   (10,destination+0x3000),(11,word i),(12,word (0x3000 - i*24)),(13,word (3 - i)),
   (14,position i + 8),(15,0xfff),(16,8),(17,0xfffffffffffff000)]

def setupRegs (r : RegMap) (p : Kind) := Reserved.update r (live p.index)

def expanded (p : Kind) :=
  (7,BitVec.setWidth 64 p.tag) :: (30,position p.index) :: live p.index

def readyAt (p : Kind) (m : Memory) (x n : Nat) (s : Early.State) : Prop :=
  if Reserved.known s.regs (expanded p) then
    s.regs.get 28 = word x ∧ s.regs.get 29 = word (RegionLayout.pageBytes n) ∧ s.mem = m
  else False

def work (src : Bytes) (rest : Memory) := input src :: rest
def loadAt (xs : Bytes) (off : Nat) :=
  Load.extend .ld ((input xs).read (physical (destination + word off)) 8)

private def pick (pc : Addr) :=
  [rv_next% base [37], rv_next% base [47], rv_next% base [51], rv_next% base [56]].contains pc

private def down (x : Addr) := applyWord (· &&& ·) x 0xfffffffffffff000
private def up (x : Addr) := down (applyWord (· + ·) x 0xfff)
private def size (x z : Addr) := applyWord (· - ·) z x
private def sat (x z : Addr) :=
  let n := size x z
  let carry := if z.ult n then (1 : Addr) else 0
  applyWord (· &&& ·) (applyWord (· + ·) carry 0xffffffffffffffff) n

private def choices (p : Kind) (m : Memory) (x n : Nat) (a len : Addr) : Prop :=
  let z := applyWord (· + ·) len a
  let expected := word (RegionLayout.pageBytes n)
  match p with
  | .ram =>
    let u := up a
    let k := sat u (down z)
    bcond .BGEU a 0xfffffffffffff001 = false ∧ bcond .BNE k 0 = true ∧
    u = word x ∧ k = expected ∧ m = m
  | _ =>
    let u := down a
    let k := size u (up z)
    bcond .BGEU z 0xfffffffffffff001 = false ∧ bcond .BEQ k 0 = false ∧
    u = word x ∧ k = expected ∧ m = m

private theorem computed (p : Kind) (r : RegMap) (xs : Bytes) (rest : Memory) (x n : Nat) :
    let src := (p.row x n).put xs (p.index*24)
    let m := work src rest
    obligations pick (rv_next% base [62]) (readyAt p m x n) (rv_next% base [33])
      ⟨setupRegs r p,m⟩ p.calc =
      choices p m x n (loadAt src (p.index*24)) (loadAt src (p.index*24+8)) := by
  dsimp only
  cases p <;> kernel_rfl

private theorem loaded (p : Kind) (xs : Bytes) (x n : Nat) :
    let i := p.index * 24
    let src := (p.row x n).put xs i
    loadAt src i = word x ∧ loadAt src (i+8) = word n := by
  have off {j : Nat} (h : j ∈ [0,8,24,32,48,56]) (xs : Bytes) :
      loadAt xs j = read xs j 8 := by
    have e : (input xs).offset (physical (destination + word j)) = j := by
      change (input (fun _ => 0)).offset (physical (destination + word j)) = j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h <;> subst j <;> decide +kernel
    unfold loadAt Load.extend Span.read
    rw [e]
    rfl
  dsimp only
  cases p <;> constructor
  all_goals rw [off (by decide)]; apply Eq.trans _ (pack_eq _); kernel_rfl

private theorem floor_eq (x : Nat) (ha : x % 4096 = 0) (top : x < 2^64) :
    down (word x) = word x := by
  rw [down,applyWord_eq,M0.Runtime.Geometry.Normalize.align]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,word,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt top,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega

private theorem ceil_eq (x : Nat) (top : x + 4095 < 2^64) :
    up (word x) = word (RegionLayout.pageBytes x) := by
  rw [up,down,applyWord_eq,applyWord_eq]
  exact M0.Runtime.Geometry.Normalize.pageUp_eq _ top

private theorem page {n : Nat} (h : n % 4096 = 0) : RegionLayout.pageBytes n = n := by
  unfold RegionLayout.pageBytes
  omega

private theorem beforeLimit {x : Nat} (h : x + 4095 < 2^64) :
    bcond .BGEU (word x) 0xfffffffffffff001 = false := by
  rw [bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt,word,BitVec.toNat_ofNat]
  change x % 2^64 < 0xfffffffffffff001
  omega

private theorem size_eq {x n : Nat} (h : x < 2^64) :
    size (word x) (word (x+n)) = word n := by
  rw [size,applyWord_eq,word,word,BitVec.ofNat_sub_ofNat_of_le _ _ h (by omega),
    Nat.add_sub_cancel_left]
  rfl

private theorem sat_eq {x n : Nat} (h : x+n < 2^64) :
    sat (word x) (word (x+n)) = word n := by
  have no : ¬ (word (x+n)).ult (word n) = true := by
    simp only [BitVec.ult_iff_toNat_lt,word,BitVec.toNat_ofNat]
    omega
  simp only [sat,size_eq (by omega : x < 2^64),ite_eq_right no,applyWord_eq]
  exact BitVec.allOnes_and

private theorem nz {n : Nat} (h : 0 < n) (t : n < 2^64) : word n ≠ 0 := by
  intro bad
  have eq := congrArg BitVec.toNat bad
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt t] at eq
  change n = 0 at eq
  omega

private theorem usable {x n : Nat} (m : Memory) (hx : x % 4096 = 0) (hn : n % 4096 = 0)
    (pos : 0 < n) (h : x+n < 2^64) :
    choices .ram m x n (word x) (word n) := by
  have pageEnd : (x+n) % 4096 = 0 := by omega
  have tx : x+4095 < 2^64 := by omega
  have eq : word n + word x = word (x+n) := by rw [BitVec.add_comm]; exact (BitVec.ofNat_add ..).symm
  simp only [choices,applyWord_eq,eq,ceil_eq _ tx,page hx,page hn,floor_eq _ pageEnd h,
    sat_eq h,beforeLimit tx]
  exact ⟨trivial,by rw [bcond,bne_iff_ne]; exact nz pos (by omega),
    trivial,trivial,trivial⟩

private theorem reserved {x n : Nat} (m : Memory) (hx : x % 4096 = 0)
    (pos : 0 < n) (h : x + RegionLayout.pageBytes n < 2^64)
    (p : Kind) (notRam : p ≠ .ram) :
    choices p m x n (word x) (word n) := by
  have bound : x+n+4095 < 2^64 := by unfold RegionLayout.pageBytes at h; omega
  have tx : x < 2^64 := by omega
  have eq : word n + word x = word (x+n) := by rw [BitVec.add_comm]; exact (BitVec.ofNat_add ..).symm
  have round : RegionLayout.pageBytes (x+n) = x + RegionLayout.pageBytes n := by
    unfold RegionLayout.pageBytes
    omega
  have pn : 0 < RegionLayout.pageBytes n := by unfold RegionLayout.pageBytes; omega
  cases p
  · contradiction
  all_goals
    simp only [choices,applyWord_eq,eq,ceil_eq _ bound,round,floor_eq _ hx tx,
      size_eq tx,beforeLimit bound]
    exact ⟨trivial,by rw [bcond,beq_eq_false_iff_ne]; exact nz pn (by omega),
      trivial,trivial,trivial⟩

def stores := (normalizeRegions_at58.drop 4).take 3
def advance := normalizeRegions_at58.drop 7 ++ normalizeRegions_at29

def saveRegs (p : Kind) (r : RegMap) (x n : Nat) :=
  ((Reserved.update r (expanded p)).set 28 (word x)).set 29 (word (RegionLayout.pageBytes n))

private def slot (a : Addr) (j n : Nat) :=
  let s := input (fun _ => 0)
  legal a n = true ∧ s.covers (physical a) n = true ∧ s.offset (physical a) = j

private theorem offsets (p : Kind) :
    let i := p.index
    slot (position i + 0) (i*24) 8 ∧ slot (position i + 8) (i*24+8) 8 ∧
    slot (position i + 16) (i*24+16) 1 := by
  cases p <;> unfold slot <;> decide +kernel

def storeRow (p : Kind) (x n : Nat) (xs : Bytes) :=
  (p.row x (RegionLayout.pageBytes n)).put xs (p.index*24)

private theorem save (p : Kind) (r : RegMap) (xs : Bytes) (rest : Memory) (x n : Nat) :
    let q := saveRegs p r x n
    Early.run (rv_next% base [62]) ⟨q,work xs rest⟩ stores =
      some ((rv_next% base [65]),⟨q,work (storeRow p x n xs) rest⟩) := by
  dsimp only
  obtain ⟨ha,hb,hc⟩ := offsets p
  rw [show stores = [normalizeRegions_at58[4],normalizeRegions_at58[5],normalizeRegions_at58[6]] by rfl]
  unfold work input
  refine Eq.trans (run_store .sd 30 28 0 (position p.index + 0) (rv_next% base [63]) (p.index*24)
    (by kernel_rfl) rfl (by kernel_rfl) (by rfl) ha.1 ha.2.1 ha.2.2) ?_
  refine Eq.trans (run_store .sd 30 29 8 (position p.index + 8) (rv_next% base [64]) (p.index*24+8)
    (by kernel_rfl) rfl (by kernel_rfl) (by rfl) hb.1 hb.2.1 hb.2.2) ?_
  refine Eq.trans (run_store .sb 30 7 16 (position p.index + 16) (rv_next% base [65]) (p.index*24+16)
    (by kernel_rfl) rfl (by kernel_rfl) (by rfl) hc.1 hc.2.1 hc.2.2) ?_
  cases p <;> rfl

def Loop (i : Nat) (m : Memory) (s : Early.State) : Prop :=
  if Reserved.known s.regs (live i) then s.mem = m else False

private theorem continueLoop (p : Kind) (r : RegMap) (m : Memory) (x n : Nat) :
    obligations (fun _ => false) p.nextPC (Loop (p.index+1) m) (rv_next% base [65])
      ⟨saveRegs p r x n,m⟩ advance = (m = m) := by
  cases p <;> kernel_rfl

def Kind.body (p : Kind) := p.calc ++ (stores ++ advance)

theorem iteration (p : Kind) (xs : Bytes) (rest : Memory) (x n : Nat) {s : Early.State}
    (h : Loop p.index (work xs rest) s)
    (record : (p.row x n).atOffset xs (p.index*24))
    (start : x % 4096 = 0) (pos : 0 < n)
    (top : x + RegionLayout.pageBytes n < 2^64) (exactRAM : p = .ram → n % 4096 = 0) :
    ∃ t, Early.run (rv_next% base [33]) s p.body = some (p.nextPC,t) ∧
      Loop (p.index+1) (work (storeRow p x n xs) rest) t := by
  obtain ⟨r,m⟩ := s
  unfold Loop at h
  split at h
  case isFalse => contradiction
  rename_i regs
  dsimp only at regs h
  subst m
  have check := computed p r xs rest x n
  have words := loaded p xs x n
  dsimp only at words check
  rw [Region.put_eq _ _ _ record] at words check
  rw [setupRegs,Reserved.update_eq r _ regs,words.1,words.2] at check
  have prove : choices p (work xs rest) x n (word x) (word n) := by
    by_cases hp : p = .ram
    · have hn := exactRAM hp
      rw [page hn] at top
      rw [hp]
      exact usable _ start hn pos top
    exact reserved _ start pos top p hp
  obtain ⟨⟨q,v⟩,run,output⟩ := Conditions.sound (Eq.mpr check prove)
  refine chain run ?_
  unfold readyAt at output
  split at output
  case isFalse => contradiction
  rename_i ready
  obtain ⟨hx,hn,hm⟩ := output
  dsimp only at hx hn hm ready
  subst v
  have eq : saveRegs p q x n = q := by
    rw [saveRegs,Reserved.update_eq _ _ ready,set_known _ _ _ hx,set_known _ _ _ hn]
  have store := save p q xs rest x n
  have advanceOK := continueLoop p q (work (storeRow p x n xs) rest) x n
  rw [eq] at store advanceOK
  exact chain store (Conditions.sound (Eq.mpr advanceOK rfl))

end M0.Runtime.Geometry.Alignment
