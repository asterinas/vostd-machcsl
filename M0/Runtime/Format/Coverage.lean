import M0.Code.Advance
import M0.Runtime.Format.Message
import Batteries.Data.List.Lemmas

/-! Count the kernel sites in the continuation independently of the
earlier parser replay. Each nonempty slice executes its own ECALL,
advance, and either another load or the writer epilogue. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def servicePCs : Nat → List PAddr
  | 0 => []
  | 1 => requestPC :: (advance ++ done).map Site.pc
  | n+2 => requestPC :: ((advance ++ again).map Site.pc ++ servicePCs (n+1))

def infoPCs : List PAddr := (entrySites ++ sites).map Site.pc ++ servicePCs 4
def nestedPCs : List PAddr := infoPCs ++ literalPath.map Site.pc ++ servicePCs 2 ++ nextSites.map Site.pc

def messagePCs : List PAddr := nestedPCs ++ innerPath.map Site.pc ++ servicePCs body.length

theorem lengths : (infoPCs.length,infoPCs.eraseDups.length) = (116,101) ∧
    (nestedPCs.length,nestedPCs.eraseDups.length) = (246,137) ∧
    nestedPCs.count requestPC = 6 := by decide +kernel

theorem messageLength : (messagePCs.length,messagePCs.eraseDups.length) = (527,137) ∧
    messagePCs.count requestPC = 54 := by decide +kernel

def digitsPCs := messagePCs ++ rangePath.map Site.pc

theorem digitsLength : (digitsPCs.length,digitsPCs.eraseDups.length) = (592,191) ∧
    digitsPCs.count requestPC = 54 := by decide +kernel

/-- Each execution includes all three blocks and visits the same eight
loop sites once per byte. Count static PCs separately from iterations. -/
def integralPCs := digitsPCs ++ hexCode.sites.map Site.pc

theorem integralLength : (integralPCs.length,integralPCs.eraseDups.length) = (613,212) ∧
    integralPCs.count requestPC = 54 := by decide +kernel

theorem digitSteps {ds : List LowerHex.Byte} {b : BootConfig} {r q : RegMap} {v : PAddr}
    (out : LowerHex.Output hexLayout hexBuffer (digitsRegs b r v) (FrameMeta.trackedStart b) q ds) :
    let n := hexCode.setup.length + (ds.length * hexCode.loop.length + hexCode.call.length)
    n = 13 + 8 * ds.length ∧ 21 ≤ n ∧ n ≤ 141 := by
  obtain ⟨a,w,z⟩ := hexLengths
  have := out.nonempty
  have := out.bounds
  dsimp only
  rw [a,w,z]
  omega

theorem digitsEntry (b : BootConfig) (r : RegMap) (v : PAddr) :
    let out := digitsRegs b r v
    out.get 10 = FrameMeta.trackedStart b ∧ out.get 2 = hexSP ∧
    out.get 16 = innerSP ∧ out.get 15 = 0 ∧ out.get 1 = (rv_next% rangePC [19]) := by
  dsimp only
  repeat' first | apply And.intro | kernel_rfl

/-- One digit loop visit for each byte stored, followed by the complete
signedness test, prefix helper, indirect writer and LowerHex return. -/
def endpointPCs (n : Nat) :=
  hexCode.setup.map Site.pc ++ (List.replicate n (hexCode.loop.map Site.pc)).flatten ++
    (hexCode.call ++ integralCode.sites ++ writer).map Site.pc ++ servicePCs n ++
    hexExit.map Site.pc

def rangeTrace (lo hi : Nat) :=
  digitsPCs ++ endpointPCs lo ++ (toDots ++ writer).map Site.pc ++ servicePCs 2 ++
    (toRangeEnd ++ hexEntry).map Site.pc ++ endpointPCs hi

/-- One iteration of each data-dependent loop suffices to count distinct
PCs. This is a counting witness, not an assumption on the RAM bounds. -/
def rangePCs := rangeTrace 1 1

theorem rangeLength : (rangePCs.length,rangePCs.eraseDups.length) = (871,316) ∧
    rangePCs.count requestPC = 58 := by decide +kernel

private theorem services (n : Nat) : (servicePCs (n+1)).length = 5*(n+1)+1 ∧
    (servicePCs (n+1)).count requestPC = n+1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have sizes : ((advance ++ again).map Site.pc).length = 4 ∧
        ((advance ++ again).map Site.pc).count requestPC = 0 := by decide +kernel
    rw [servicePCs,List.length_cons,List.length_append,sizes.1,ih.1,List.count_cons_self,
      List.count_append,sizes.2,ih.2]
    omega

private theorem visits (n : Nat) :
    let pcs := (List.replicate n (hexCode.loop.map Site.pc)).flatten
    pcs.length = 8*n ∧ pcs.count requestPC = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have size : (hexCode.loop.map Site.pc).length = 8 ∧
        (hexCode.loop.map Site.pc).count requestPC = 0 := by decide +kernel
    dsimp only at ih ⊢
    rw [List.replicate_succ,List.flatten_cons,List.length_append,List.count_append,
      size.1,size.2,ih.1,ih.2]
    omega

private theorem endpointSteps {n : Nat} (pos : 0 < n) :
    (endpointPCs n).length = 105 + 13*n ∧ (endpointPCs n).count requestPC = n := by
  obtain _ | n := n
  · contradiction
  have sizes : (hexCode.setup.map Site.pc).length = 3 ∧
      (hexCode.setup.map Site.pc).count requestPC = 0 ∧
      ((hexCode.call ++ integralCode.sites ++ writer).map Site.pc).length = 98 ∧
      ((hexCode.call ++ integralCode.sites ++ writer).map Site.pc).count requestPC = 0 ∧
      (hexExit.map Site.pc).length = 3 ∧ (hexExit.map Site.pc).count requestPC = 0 := by
    decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := sizes
  obtain ⟨u,v⟩ := services n
  obtain ⟨p,q⟩ := visits (n+1)
  simp only [endpointPCs,List.length_append,List.count_append,a,b,c,d,e,f,u,v,p,q]
  omega

theorem rangeSteps {lo hi : Nat} (low : 0 < lo) (high : 0 < hi) :
    (rangeTrace lo hi).length = 845 + 13*(lo+hi) ∧
    (rangeTrace lo hi).count requestPC = 56 + lo+hi := by
  have sizes : ((toDots ++ writer).map Site.pc).length = 15 ∧
      ((toDots ++ writer).map Site.pc).count requestPC = 0 ∧
      ((toRangeEnd ++ hexEntry).map Site.pc).length = 17 ∧
      ((toRangeEnd ++ hexEntry).map Site.pc).count requestPC = 0 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := sizes
  obtain ⟨p,q⟩ := endpointSteps low
  obtain ⟨s,t⟩ := endpointSteps high
  have u : (servicePCs 2).length = 11 := (services 1).1
  have v : (servicePCs 2).count requestPC = 2 := (services 1).2
  have z : digitsPCs.length = 592 := (Prod.mk.inj digitsLength.1).1
  simp only [rangeTrace,List.length_append,List.count_append,z,digitsLength.2,a,b,c,d,p,q,s,t,u,v]
  omega

private theorem serviceSubset : ∀ n, servicePCs n ⊆ servicePCs 2
  | 0 => by simp [servicePCs]
  | 1 => fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  | n+2 => by
    let step := requestPC :: (advance ++ again).map Site.pc
    change step ++ servicePCs (n+1) ⊆ step ++ servicePCs 1
    intro pc h
    exact (List.mem_append.mp h).elim (fun a => List.mem_append_left _ a)
      (fun a => serviceSubset (n+1) a)

private theorem visitMem {n : Nat} (pos : 0 < n) (pc : PAddr) :
    pc ∈ (List.replicate n (hexCode.loop.map Site.pc)).flatten ↔ pc ∈ hexCode.loop.map Site.pc := by
  simp only [List.mem_flatten,List.mem_replicate]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,h⟩
    exact h
  · exact fun h => ⟨_,⟨Nat.ne_of_gt pos,rfl⟩,h⟩

private theorem rangeMem {lo hi : Nat} (low : 0 < lo) (high : 0 < hi) (pc : PAddr) :
    pc ∈ rangeTrace lo hi ↔ pc ∈ rangePCs := by
  simp only [rangePCs,rangeTrace,List.mem_append]
  by_cases serv : pc ∈ servicePCs 2
  · simp only [serv,or_true,true_or]
  have no (n : Nat) : pc ∉ servicePCs n := fun h => serv (serviceSubset n h)
  simp only [endpointPCs,List.mem_append,visitMem low,visitMem high,visitMem (n := 1) (by decide),no]

private theorem uniqueCount {a b : List PAddr} (h : ∀ pc, pc ∈ a ↔ pc ∈ b) :
    a.eraseDups.length = b.eraseDups.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup List.nodup_eraseDups List.nodup_eraseDups).mpr
  intro pc
  simpa only [List.mem_eraseDups] using h pc

/-- Varying either endpoint length only revisits sites already present
in the counting witness. The separator itself exercises both writer branches. -/
theorem rangeCoverage {lo hi : Nat} (low : 0 < lo) (high : 0 < hi) :
    (rangeTrace lo hi).eraseDups.length = 316 :=
  (uniqueCount (rangeMem low high)).trans (Prod.mk.inj rangeLength.1).2

/-- Finish both formatting calls, write the newline, release the lock
and return from the logger. -/
def logTailPCs := (toNewline ++ writer).map Site.pc ++ servicePCs 1 ++
  (afterNewline ++ Unlock.sites).map Site.pc

def logTrace (lo hi : Nat) := rangeTrace lo hi ++ logTailPCs

theorem logSteps {lo hi : Nat} (low : 0 < lo) (high : 0 < hi) :
    (logTrace lo hi).length = 920 + 13*(lo+hi) ∧
    (logTrace lo hi).count requestPC = 57 + lo+hi := by
  have sizes : logTailPCs.length = 75 ∧ logTailPCs.count requestPC = 1 := by decide +kernel
  obtain ⟨steps,calls⟩ := rangeSteps low high
  rw [logTrace,List.length_append,List.count_append,steps,calls,sizes.1,sizes.2]
  omega

theorem logCoverage {lo hi : Nat} (low : 0 < lo) (high : 0 < hi) :
    (logTrace lo hi).eraseDups.length = 341 := by
  have same (pc : PAddr) : pc ∈ logTrace lo hi ↔ pc ∈ logTrace 1 1 := by
    rw [logTrace,logTrace,List.mem_append,List.mem_append,rangeMem low high]
    rfl
  exact (uniqueCount same).trans (by decide +kernel)

end M0.Runtime.Format.Console
