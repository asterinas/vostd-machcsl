import M0.Memory.Regions.Normalize.Visited
import M0.Memory.Allocator.Input
import M0.Runtime.Init.KernelInit.Isa

/-! Scan the published records and observe the seven doublewords
written by the allocator. Leave the restored stack bytes existential. -/
namespace M0.Allocator
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536


open M0.Rust.PostFdt Regions.Normalize

def program := replay Sites.all Sites.indices
def scanRows := code Sites.all.flatten
def extraRows := enterRows ++ scanRows

theorem visited : ∀ x ∈ scanRows, x ∈ code program :=
  Regions.Normalize.visited Sites.all Sites.indices (by decide +kernel)

theorem counts : enterRows.length = 12 ∧ scanRows.length = 100 ∧ program.length = 156 := by
  decide +kernel

def tableMem (vs : Bytes) : Memory :=
  [⟨KA.highPA KA.earlyInfo, Copy.infoSize, vs⟩, ⟨earlyPA, 4, Publish.bytes 2⟩,
   ⟨KernelInit.Isa.logPA, 1, fun _ => 0⟩]

def work (xs vs : Bytes) : Memory :=
  ⟨phys sp,0xa0,xs⟩ :: ⟨lockPA,4,Publish.bytes 1⟩ ::
  ⟨lockPA + 8,56,fun _ => 0⟩ :: tableMem vs

def selected (ys : Bytes) (l : RegionLayout := linkedRegions) :=
  KernelInit.Cpus.present ys 0
    [1, l.main.start, BitVec.ofNat 64 l.dtbStart, 0, 0, l.main.start, 0]

def inspect (l : RegionLayout) (s : State) : Option Memory :=
  match s.mem with
  | a :: f :: d :: rest =>
    if checkWord (s.regs.get 2) KernelInit.linked.second &&
       checkWord a.base (phys sp) && a.len == 0xa0 &&
       checkWord f.base lockPA && f.len == 4 &&
       checkWord d.base (lockPA + 8) && d.len == 56 &&
       (List.range 4).all (fun i => f.bytes i == Publish.bytes 0 i) &&
       selected d.bytes l
    then some rest else none
  | _ => none

/-- Run the linked allocator on the given normalized table. The
comparison order, lock release and seven result words are all checked. -/
def SelectOK (l : RegionLayout) : Prop :=
  ∀ (r : RegMap) (xs vs : Bytes),
    observe checkPC ⟨acquired r, work (stored r xs) (seedFor l.regions vs)⟩
      program retPC (inspect l) = some (tableMem (seedFor l.regions vs))

theorem certificate : SelectOK linkedRegions := by
  intro r xs vs
  kernel_rfl

theorem fields (ys : Bytes) {l : RegionLayout} (h : selected ys l = true) :
    read ys 0 8 = 1 ∧ read ys 8 8 = l.main.start ∧ read ys 16 8 = BitVec.ofNat 64 l.dtbStart ∧
    read ys 24 8 = 0 ∧ read ys 32 8 = 0 ∧ read ys 40 8 = l.main.start ∧ read ys 48 8 = 0 := by
  simp only [selected, KernelInit.Cpus.present, Bool.and_eq_true, checkWord_eq, and_true] at h
  exact h

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def result (gp : Addr) (cpu : CPU) (vs : Bytes) (l : RegionLayout := linkedRegions) : IProp GF := iprop%
  ∃ (r : RegMap) (xs ys : Bytes), ⌜r.get 2 = KernelInit.linked.second ∧ selected ys l = true ∧ r.get 3 = gp⌝ ∗
    gprFile cpu r ∗ block (phys sp) 0xa0 xs ∗ status lockPA 0 ∗ block (lockPA+8) 56 ys ∗
    owns (tableMem vs)

theorem sound {layout : RegionLayout} (cpu : CPU) (vs : Bytes) (gp : Addr) (s : State) (hg : s.regs.get 3 = gp)
    (h : inspect layout s = some (tableMem vs)) :
    s.own (GF := GF) cpu ⊢ result gp cpu vs layout := by
  obtain ⟨r,m⟩ := s
  match m with
  | ⟨a,n,x⟩ :: ⟨b,k,y⟩ :: ⟨c,l,z⟩ :: rest =>
    simp only [inspect] at h
    split at h
    case isFalse => contradiction
    rename_i hh
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hh
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,hy⟩,hz⟩ := hh
    obtain rfl := Option.some.inj h
    have hf : block lockPA 4 y ⊢@{IProp GF} status lockPA 0 := block_congr hy
    simp only [State.own,owns,Span.own,result]
    iintro ⟨Hr,Hs,Hf,Hd,Hm⟩
    iexists r,x,z
    iframe Hr Hs Hd Hm
    isplit
    · ipureintro; exact ⟨hs,hz,hg⟩
    iapply hf $$ Hf
  | [] | [_] | [_,_] => contradiction

theorem SelectOK.scan {l : RegionLayout} (ok : SelectOK l) (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs vs : Bytes) (h : encodes (slice vs 0x38) l.regions) :
    path (GF := GF) cpu c checkPC (State.own cpu ⟨acquired r, work (stored r xs) vs⟩)
      scanRows retPC (result (r.get 3) cpu vs l) := by
  have ht := ok r xs vs
  rw [seedFor_eq _ _ h] at ht
  exact replay_path Sites.all Sites.indices
    (observe_path_live cpu hc (k := 3) (by decide +kernel)
      ht (sound cpu vs (r.get 3)))

theorem SelectOK.allocate {l : RegionLayout} (ok : SelectOK l) (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (hs : r.get 2 = KernelInit.linked.second)
    (xs vs : Bytes) (h : encodes (slice vs 0x38) l.regions) :
    path (GF := GF) cpu c callPC
      iprop(((gprFile cpu r ∗ block (phys sp) 0xa0 xs) ∗ status lockPA 0) ∗
        block (lockPA+8) 56 (fun _ => 0) ∗ owns (tableMem vs))
      extraRows retPC (result (r.get 3) cpu vs l) := by
  refine ((enter cpu hc r hs xs).frame _).append ((ok.scan cpu hc r xs vs h).consequence ?_ .rfl)
  simp only [State.own, work, owns, Span.own]
  rw [show block (GF := GF) lockPA 4 (Publish.bytes 1) = status lockPA 1 from rfl]
  iintro ⟨⟨⟨Hr,Hlock⟩,Hs⟩,Hd,Hm⟩
  iframe Hr Hs Hd Hm
  iexact Hlock

theorem allocate (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (hs : r.get 2 = KernelInit.linked.second)
    (xs vs : Bytes) (h : describes vs) :
    path (GF := GF) cpu c callPC
      iprop(((gprFile cpu r ∗ block (phys sp) 0xa0 xs) ∗ status lockPA 0) ∗
        block (lockPA+8) 56 (fun _ => 0) ∗ owns (tableMem vs))
      extraRows retPC (result (r.get 3) cpu vs) :=
  certificate.allocate cpu hc r hs xs vs h

end M0.Allocator
