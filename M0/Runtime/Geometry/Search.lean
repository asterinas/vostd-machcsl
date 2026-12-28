import M0.Runtime.Geometry.Conditions
import M0.Memory.Regions.Normalize.Table

/-! The merger walks the three input spans six times. For each pass
we prove the tag and next endpoint, starting only with the current
endpoint, fixed loop registers and the actual three memory records.
The two nested comparisons use 0xffffffffffffffff for a span whose
upper endpoint has already been visited. The RAM end is page-aligned
and representable, so that sentinel can never win a comparison. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

inductive Pass where
  | low | first | image | middle | blob | last

namespace Pass

def index : Pass → Nat
  | .low => 0 | .first => 1 | .image => 2 | .middle => 3 | .blob => 4 | .last => 5

def begin (l : RegionLayout) : Pass → Nat
  | .low => 0 | .first => l.ram.base | .image => l.kernelStart
  | .middle => l.kernelEnd | .blob => l.dtbStart | .last => l.dtbEnd

def finish (l : RegionLayout) : Pass → Nat
  | .low => l.ram.base | .first => l.kernelStart | .image => l.kernelEnd
  | .middle => l.dtbStart | .blob => l.dtbEnd | .last => l.ram.limit

def tag : Pass → Addr
  | .low => 1 | .image => 4 | .blob => 5 | _ => 8

def indices (p : Pass) : List Nat :=
  match p with
  | .low => [3,4,5,6,5,6,5,6,7,8,9,10,11,12,13,11,12,13]
  | _ =>
    let hitK := p.index == 2
    let hitD := p.index == 4
    [3,4,5,16,17,18,19] ++ (if hitK then [25] else []) ++ [20,19] ++
    (if hitD then [25] else []) ++ [20,7,21,8,22,9,10,11] ++
    (if p.index < 2 then [12,23,24] else if hitK then [26,24] else [26]) ++ [13,11] ++
    (if p.index < 3 then [12] else if p.index == 3 then [12,23,24] else if hitD then [26,24] else [26]) ++
    [13]

def program (p : Pass) := replay Merge.all p.indices

end Pass

def word (a : Nat) := BitVec.ofNat 64 a

def raw (xs : Bytes) (k : Nat) : Addr :=
  Load.extend .ld (Span.read (Span.mk (phys destination) 0x3000 xs) (physical (destination + word k)) 8)

def readEnd (rd : Nat → Addr) (a : Nat) := applyWord (· + ·) (rd (a+8)) (rd a)

def mv (x : Addr) := applyWord (· + ·) 0 x

def cursor := base + 0x1a4
def emit := base + 0x2d6

def data (l : RegionLayout) (dst : Bytes) : Bytes :=
  let ram := span l.ram.base l.ram.limit 8
  let image := span l.kernelStart l.kernelEnd 4
  let blob := span l.dtbStart l.dtbEnd 5
  blob.put (image.put (ram.put dst 0) 24) 48

def regs (r : RegMap) (n x h : Addr) :=
  let r := (((r.set 2 sp).set 5 0xaaaaaaaaaaaaaaab).set 6 tmp).set 8 Collect.output
  let r := (((r.set 9 destination).set 10 (destination + 0x48)).set 11 n).set 12 (tmp + 0x3000)
  let r := (((r.set 13 0x30).set 14 (destination + 0x28)).set 15 x).set 16 (destination + 0x20)
  ((r.set 17 0x1ff).set 18 h).set 19 0x3000 |>.set 20 0x48

def fixed (r : RegMap) : Bool :=
  checkWord (r.get 2) sp && checkWord (r.get 5) 0xaaaaaaaaaaaaaaab && checkWord (r.get 6) tmp &&
  checkWord (r.get 8) Collect.output && checkWord (r.get 9) destination &&
  checkWord (r.get 10) (destination + 0x48) && checkWord (r.get 12) (tmp + 0x3000) &&
  checkWord (r.get 13) 0x30 && checkWord (r.get 14) (destination + 0x28) &&
  checkWord (r.get 16) (destination + 0x20) && checkWord (r.get 17) 0x1ff &&
  checkWord (r.get 19) 0x3000 && checkWord (r.get 20) 0x48

def prepared (m : Memory) (n x h z tag : Addr) (s : Early.State) : Prop :=
  if fixed s.regs then
    s.regs.get 11 = n ∧ s.regs.get 15 = x ∧ s.regs.get 18 = h ∧
    s.regs.get 29 = z ∧ s.regs.get 7 = tag ∧ s.mem = m
  else False

private def pick (pc : Addr) : Bool :=
  [0x1c6,0x1d0,0x230,0x24c,0x250,0x260,0x29e,0x2b4,0x2ce].contains (pc - base).toNat

private def slt (x y : Addr) : Addr := if x.ult y then 1 else 0
private def byte (x : Addr) := applyWord (· &&& ·) x 0xff
private def weight (rd : Nat → Addr) (x : Addr) (a : Nat) (tag : Addr) :=
  let m := (slt x (rd a)) ^^^ (0xffffffffffffffff : Addr)
  let ok := applyWord (· &&& ·) m (slt x (readEnd rd a))
  byte (applyWord (· ||| ·) (applyWord (· + ·) ok 0xffffffffffffffff) tag)

private def bound (rd : Nat → Addr) (x : Addr) (a : Nat) (past : Bool) :=
  let v := if past then readEnd rd a else rd a
  let ok := applyWord (· ||| ·) (slt x (rd a)) (slt x (readEnd rd a))
  applyWord (· ||| ·) (applyWord (· + ·) ok 0xffffffffffffffff) (mv v)

private def choices (rd : Nat → Addr) (p : Pass) (l : RegionLayout) (m : Memory) (n x h : Addr) :=
  let low := p.index == 0
  let pk := p.index ≥ 2
  let pd := p.index ≥ 4
  let wk := weight rd x 24 4
  let wd := weight rd x 48 5
  let tk := if p.index == 2 then mv wk else byte 8
  let td := if p.index == 4 then mv wd else byte tk
  let start := if low then rd 0 else mv (readEnd rd 0)
  let bk := bound rd x 24 (decide pk)
  let bd := bound rd x 48 (decide pd)
  let keepK := low || decide (p.index ≥ 3)
  let keepD := decide (p.index < 3) || p.index == 5
  let nextK := if keepK then start else mv bk
  let result := if keepD then nextK = word (p.finish l) else mv bd = word (p.finish l)
  let post := n = n ∧ x = x ∧ h = h ∧ result ∧
    (if low then (1 : Addr) else td) = p.tag ∧ m = m
  let tail :=
    bcond .BGEU x (rd 24) = decide pk ∧
    bcond .BLTU start bk = keepK ∧
    bcond .BGEU x (rd 48) = decide pd ∧
    bcond .BLTU nextK bd = keepD ∧ post
  if low then
    bcond .BLTU x (rd 0) = true ∧ bcond .BLTU x (rd 24) = true ∧
    bcond .BLTU x (rd 48) = true ∧ bcond .BLTU x (rd 0) = true ∧
    bcond .BLTU x (rd 0) = true ∧ tail
  else
    bcond .BLTU x (rd 0) = false ∧
    bcond .BGEU x (applyWord (· + ·) (rd 0) (rd 8)) = false ∧
    bcond .BLTU (byte 8) wk = (p.index != 2) ∧
    bcond .BLTU (byte tk) wd = (p.index != 4) ∧
    bcond .BLTU x (rd 0) = false ∧ bcond .BLTU x (readEnd rd 0) = true ∧
    bcond .BLTU x (rd 0) = false ∧ tail

private theorem checked (p : Pass) (l : RegionLayout) (r : RegMap) (xs dst : Bytes) (n x h : Addr) :
    let m := work xs (data l dst)
    obligations pick emit (prepared m n x h (word (p.finish l)) p.tag) cursor
      ⟨regs r n x h,m⟩ p.program = choices (raw (data l dst)) p l m n x h := by
  dsimp only
  cases p <;> kernel_rfl

private theorem raw_eq (xs : Bytes) (k : Nat) (h : k ∈ [0,8,24,32,48,56]) :
    raw xs k = Early.read xs k 8 := by
  unfold raw Load.extend Span.read
  have eq : (Span.mk (phys destination) 0x3000 xs).offset (physical (destination + word k)) = k := by
    change (Span.mk (phys destination) 0x3000 (fun _ => 0)).offset (physical (destination + word k)) = k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> subst k <;> kernel_rfl
  rw [eq]

private theorem values (l : RegionLayout) (dst : Bytes) :
    let rd := raw (data l dst)
    rd 0 = word l.ram.base ∧ rd 8 = word (l.ram.limit - l.ram.base) ∧
    rd 24 = word l.kernelStart ∧ rd 32 = word (l.kernelEnd - l.kernelStart) ∧
    rd 48 = word l.dtbStart ∧ rd 56 = word (l.dtbEnd - l.dtbStart) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals rw [raw_eq _ _ (by decide)]; apply Eq.trans _ (pack_eq _); kernel_rfl

private theorem mv_eq (x : Addr) : mv x = x := by
  rw [mv,applyWord_eq]; apply BitVec.zero_add

private theorem advance {a z : Nat} (h : a < z) : word (z-a) + word a = word z := by
  rw [word,word,word, ← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.le_of_lt h)]

private theorem ult {a z : Nat} (h : a < z) (top : z < 2^64) : (word a).ult (word z) = true := by
  rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans h top), Nat.mod_eq_of_lt top]
  exact h

private theorem ge {a z : Nat} (h : z ≤ a) (top : a < 2^64) : (word a).ult (word z) = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt top,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h top)]
  omega

private theorem justified (p : Pass) {l : RegionLayout} (v : l.Valid) (dst : Bytes)
    (m : Memory) (n h : Addr) :
    choices (raw (data l dst)) p l m n (word (p.begin l)) h := by
  obtain ⟨q0,q8,q24,q32,q48,q56⟩ := values l dst
  have a := v.low
  have b := v.before
  have c := v.kernel
  have d := v.gap
  have e := v.blob
  have f := v.after
  have g := v.top
  have ba := advance (show l.ram.base < l.ram.limit by omega)
  have ab : word l.ram.base + word (l.ram.limit - l.ram.base) = word l.ram.limit :=
    (BitVec.add_comm ..).trans ba
  have g' := v.topPage
  have hi : (word l.ram.limit).ult (BitVec.allOnes 64) = true := by
    rw [BitVec.ult_iff_toNat_lt,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt g]
    change l.ram.limit < 0xffffffffffffffff
    omega
  have zero_or (w : Addr) : (0 : Addr) ||| w = w := BitVec.zero_or
  cases p
  all_goals
    simp only [choices,Pass.index,Pass.begin,Pass.finish,Pass.tag,weight,bound,mv_eq,readEnd,
      show 0+8 = 8 from rfl, show 24+8 = 32 from rfl, show 48+8 = 56 from rfl, q0,q8,q24,q32,q48,q56,
      applyWord_eq, ba,ab, advance c,advance e,slt,bcond]
    simp (config := { decide := true }) only [ite_true,ite_false,and_true, true_and]
    simp (disch := omega) only [ult, ge, ite_true, ite_false, Bool.false_eq_true, true_and,
      decide_false, decide_true, Bool.not_true, Bool.not_false]
    simp (disch := omega) only [show ((1:Addr) ||| 1) + 0xffffffffffffffff = 0 by decide,
      show (1:Addr) + 0xffffffffffffffff = 0 by decide,
      show (0:Addr) + 0xffffffffffffffff = BitVec.allOnes 64 by decide,
      zero_or, BitVec.allOnes_or,hi,ult,ge]
    decide

def stage (m : Memory) (n x h : Addr) (s : Early.State) : Prop :=
  if fixed s.regs then s.regs.get 11 = n ∧ s.regs.get 15 = x ∧ s.regs.get 18 = h ∧ s.mem = m
  else False

theorem regs_eq {r : RegMap} {n x h : Addr} (ok : fixed r = true)
    (hn : r.get 11 = n) (hx : r.get 15 = x) (hh : r.get 18 = h) : regs r n x h = r := by
  simp only [fixed, Bool.and_eq_true, checkWord_eq, _root_.and_assoc] at ok
  obtain ⟨h2,h5,h6,h8,h9,h10,h12,h13,h14,h16,h17,h19,h20⟩ := ok
  unfold regs
  dsimp only
  rw [set_known r _ _ h2,set_known r _ _ h5,set_known r _ _ h6,set_known r _ _ h8,
    set_known r _ _ h9,set_known r _ _ h10,set_known r _ _ hn,set_known r _ _ h12,
    set_known r _ _ h13,set_known r _ _ h14,set_known r _ _ hx,set_known r _ _ h16,
    set_known r _ _ h17,set_known r _ _ hh,set_known r _ _ h19,set_known r _ _ h20]

theorem search {l : RegionLayout} (p : Pass) (v : l.Valid) (xs dst : Bytes) {n h : Addr}
    {s : Early.State} (hs : stage (work xs (data l dst)) n (word (p.begin l)) h s) :
    ∃ t, Early.run cursor s p.program = some (emit,t) ∧
      prepared (work xs (data l dst)) n (word (p.begin l)) h (word (p.finish l)) p.tag t := by
  obtain ⟨r,m⟩ := s
  unfold stage at hs
  split at hs
  case isFalse => contradiction
  rename_i ok
  obtain ⟨hn,hx,hh,hm⟩ := hs
  have eq := checked p l r xs dst n (word (p.begin l)) h
  dsimp only at hn hx hh hm ok eq
  rw [regs_eq ok hn hx hh] at eq
  rw [hm]
  exact Conditions.sound (Eq.mpr eq (justified p v dst _ n h))

end M0.Runtime.Geometry.Normalize
