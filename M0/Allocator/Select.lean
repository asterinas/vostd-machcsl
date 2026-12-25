import M0.Allocator.Input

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

def selected (ys : Bytes) := KernelInit.Cpus.present ys 0
  [1, chosen.start, dtb, 0, 0, chosen.start, 0]

def inspect (s : State) : Option Memory :=
  match s.mem with
  | a :: f :: d :: rest =>
    if checkWord (s.regs.get 2) KernelInit.linked.second &&
       checkWord a.base (phys sp) && a.len == 0xa0 &&
       checkWord f.base lockPA && f.len == 4 &&
       checkWord d.base (lockPA + 8) && d.len == 56 &&
       (List.range 4).all (fun i => f.bytes i == Publish.bytes 0 i) &&
       selected d.bytes
    then some rest else none
  | _ => none

theorem certificate (r : RegMap) (xs vs : Bytes) (h : describes vs) :
    observe checkPC ⟨acquired r, work (stored r xs) vs⟩ program retPC inspect =
      some (tableMem vs) := by
  rw [← seed_eq vs h]
  kernel_rfl

theorem fields (ys : Bytes) (h : selected ys = true) :
    read ys 0 8 = 1 ∧ read ys 8 8 = kernelEnd ∧ read ys 16 8 = dtb ∧
    read ys 24 8 = 0 ∧ read ys 32 8 = 0 ∧ read ys 40 8 = kernelEnd ∧ read ys 48 8 = 0 := by
  simp only [selected, KernelInit.Cpus.present, Bool.and_eq_true, checkWord_eq, and_true] at h
  exact h

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def result (gp : Addr) (cpu : CPU) (vs : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (xs ys : Bytes), ⌜r.get 2 = KernelInit.linked.second ∧ selected ys = true ∧ r.get 3 = gp⌝ ∗
    gprFile cpu r ∗ block (phys sp) 0xa0 xs ∗ status lockPA 0 ∗ block (lockPA+8) 56 ys ∗
    owns (tableMem vs)

theorem sound (cpu : CPU) (vs : Bytes) (gp : Addr) (s : State) (hg : s.regs.get 3 = gp)
    (h : inspect s = some (tableMem vs)) :
    s.own (GF := GF) cpu ⊢ result gp cpu vs := by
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

theorem scan (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs vs : Bytes) (h : describes vs) :
    path (GF := GF) cpu c checkPC (State.own cpu ⟨acquired r, work (stored r xs) vs⟩)
      scanRows retPC (result (r.get 3) cpu vs) :=
  replay_path Sites.all Sites.indices
    (observe_path_live cpu hc (k := 3) (by decide +kernel)
      (certificate r xs vs h) (sound cpu vs (r.get 3)))

theorem allocate (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (hs : r.get 2 = KernelInit.linked.second)
    (xs vs : Bytes) (h : describes vs) :
    path (GF := GF) cpu c callPC
      iprop(((gprFile cpu r ∗ block (phys sp) 0xa0 xs) ∗ status lockPA 0) ∗
        block (lockPA+8) 56 (fun _ => 0) ∗ owns (tableMem vs))
      extraRows retPC (result (r.get 3) cpu vs) := by
  refine ((enter cpu hc r hs xs).frame _).append ((scan cpu hc r xs vs h).consequence ?_ .rfl)
  simp only [State.own, work, owns, Span.own]
  rw [show block (GF := GF) lockPA 4 (Publish.bytes 1) = status lockPA 1 from rfl]
  iintro ⟨⟨⟨Hr,Hlock⟩,Hs⟩,Hd,Hm⟩
  iframe Hr Hs Hd Hm
  iexact Hlock

end M0.Allocator
