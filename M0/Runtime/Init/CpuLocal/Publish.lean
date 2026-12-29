import M0.Runtime.Init.CpuLocal

/-! The two CPU-ID stores and call to frame::meta::init. This local
rule requires gp to point at the bootstrap CPU's instance. The reset
proof supplies this premise through the live register checks. -/
namespace M0.CpuLocal
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


def idPA := KA.highPA KA.currentCpu
def countPA := KA.highPA KA.numCpus
def returnPC := rv_pc% KA.ostdInit [69]

def publishSites : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.ostdInit [50]), (rv_pc% KA.ostdInit [52]),
    (rv_pc% KA.ostdInit [63]), (rv_pc% KA.ostdInit [69])]

def publishRows := code publishSites
def twoWords (xs ys : Bytes) : Memory := [⟨idPA,4,xs⟩,⟨countPA,4,ys⟩]

def saved (r : RegMap) := r.get 1 = returnPC ∧ r.get 2 = KernelInit.linked.second ∧
  r.get 3 = KA.cpuLocal ∧ r.get 8 = 1

def check (s : State) : Option Unit :=
  match s.mem with
  | [a,b] =>
    if checkWord (s.regs.get 1) returnPC && checkWord (s.regs.get 2) KernelInit.linked.second &&
       checkWord (s.regs.get 3) KA.cpuLocal && checkWord (s.regs.get 8) 1 &&
       checkWord a.base idPA && a.len == 4 && checkWord b.base countPA && b.len == 4 &&
       (List.range 4).all (fun i => a.bytes i == Publish.bytes 0 i) &&
       (List.range 4).all (fun i => b.bytes i == Publish.bytes 1 i)
    then some () else none
  | _ => none

theorem certificate (r : RegMap) (xs ys : Bytes) (hr : ready r) (hgp : r.get 3 = KA.cpuLocal) :
    observe storePC ⟨r,twoWords xs ys⟩ publishSites KA.frameMeta check = some () := by
  have h : observe storePC
      ⟨(((r.set 2 KernelInit.linked.second).set 3 KA.cpuLocal).set 8 1).set 10 KA.currentCpu,
       twoWords xs ys⟩ publishSites KA.frameMeta check = some () := by kernel_rfl
  rw [set_known r _ _ hr.1,set_known r _ _ hgp,set_known r _ _ hr.2.1,
    set_known r _ _ (target hr hgp)] at h
  exact h

theorem publish_count : publishRows.length = 8 ∧ (cpuLocalPCs ++ publishRows.map Prod.fst).Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def atMeta (cpu : CPU) : IProp GF := iprop%
  ∃ q : RegMap, ⌜saved q⌝ ∗ gprFile cpu q ∗
    Rust.PostFdt.status idPA 0 ∗ Rust.PostFdt.status countPA 1

theorem sound (cpu : CPU) (s : State) (h : check s = some ()) :
    s.own (GF := GF) cpu ⊢ atMeta cpu := by
  obtain ⟨q,m⟩ := s
  match m with
  | [⟨a,n,xs⟩,⟨b,k,ys⟩] =>
    simp only [check] at h
    split at h
    case isFalse => contradiction
    rename_i hh
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
      _root_.and_assoc] at hh
    obtain ⟨hra,hs,hgp,h8,rfl,rfl,rfl,rfl,hx,hy⟩ := hh
    have ha : block idPA 4 xs ⊢@{IProp GF} Rust.PostFdt.status idPA 0 := block_congr hx
    have hb : block countPA 4 ys ⊢@{IProp GF} Rust.PostFdt.status countPA 1 := block_congr hy
    simp only [State.own, owns, Span.own, atMeta]
    iintro ⟨Hr,Hx,Hy,_⟩
    iexists q
    iframe Hr
    isplit
    · ipureintro; exact ⟨hra,hs,hgp,h8⟩
    isplitl [Hx]
    · iapply ha $$ Hx
    iapply hb $$ Hy
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem publish (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs ys : Bytes) (hr : ready r) (hgp : r.get 3 = KA.cpuLocal) :
    path (GF := GF) cpu c storePC (State.own cpu ⟨r,twoWords xs ys⟩)
      publishRows KA.frameMeta (atMeta cpu) :=
  observe_path cpu c hc _ _ _ _ _ _ _ (certificate r xs ys hr hgp) (sound cpu)

end M0.CpuLocal
