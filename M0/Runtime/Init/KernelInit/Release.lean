import M0.Runtime.Init.KernelInit.Acquire
import M0.Runtime.Init.KernelInit.Execute

/-! The successful exchange is followed by two doubleword stores,
a release fence, a byte store and both epilogues. -/
namespace M0.KernelInit.Isa
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

open M0.Rust.PostFdt Regions

def dataBytes := write (write (fun _ => 0) 0 8 low) 8 8 high

def before (xs : Bytes) : Memory := work xs
  [⟨isaPA, 16, fun _ => 0⟩, ⟨flagPA, 4, Publish.bytes 1⟩]

def regs : List (Reg × Addr) :=
  [(2, sp), (10, KA.isaExtensions), (11, low), (12, high), (13, flag), (14, 255), (15, 1)]

def ok (s : State) : Option Bytes :=
  match s.mem with
  | [a,b,c] =>
    if checkWord (s.regs.get 2) linked.second &&
       checkWord a.base floor && a.len == 0x30d0 &&
       checkWord b.base isaPA && b.len == 16 &&
       checkWord c.base flagPA && c.len == 4 &&
       (List.range 16).all (fun i => b.bytes i == dataBytes i) &&
       (List.range 4).all (fun i => c.bytes i == Publish.bytes 2 i)
    then some a.bytes else none
  | _ => none

theorem release_check (r : RegMap) (xs : Bytes) (hr : check r xs = true) :
    observe testPC ⟨acquired r, before xs⟩ releaseSites Cpus.savedPC ok = some xs := by
  have h :
      let q := Reserved.update r regs
      let vs := write (Cpus.linkedSP xs) 0x2de8 8 resumePC
      observe testPC ⟨acquired q, before vs⟩ releaseSites Cpus.savedPC ok = some vs := by
    dsimp only
    kernel_rfl
  simp only [check,Bool.and_eq_true,checkWord_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩ := hr
  have hv : Reserved.known r regs = true := by
    simp only [regs,Reserved.known,List.all_cons,List.all_nil,Bool.and_eq_true,
      checkWord_eq,bne_iff_ne,a,b,c,d,e,f,g]
    decide +kernel
  dsimp only [Cpus.linkedSP] at h
  rw [Reserved.update_eq _ _ hv,Dram.unchanged _ j,Dram.unchanged _ i] at h
  exact h

theorem words : read dataBytes 0 8 = low ∧ read dataBytes 8 8 = high := by decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def returned (gp : Addr) (cpu : CPU) (xs : Bytes) : IProp GF := iprop%
  ∃ r : RegMap, ⌜r.get 2 = linked.second ∧ r.get 3 = gp⌝ ∗ gprFile cpu r ∗ block floor 0x30d0 xs ∗
    block isaPA 16 dataBytes ∗ status flagPA 2

theorem sound (cpu : CPU) (xs : Bytes) (gp : Addr) (s : State) (hg : s.regs.get 3 = gp) (h : ok s = some xs) :
    s.own (GF := GF) cpu ⊢ returned gp cpu xs := by
  obtain ⟨r,m⟩ := s
  match m with
  | [⟨a,n,x⟩,⟨b,k,y⟩,⟨c,l,z⟩] =>
    simp only [ok] at h
    split at h
    case isFalse => contradiction
    rename_i hh
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hh
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,hy⟩,hz⟩ := hh
    obtain rfl := Option.some.inj h
    have hd : block isaPA 16 y ⊢@{IProp GF} block isaPA 16 dataBytes := block_congr hy
    have hf : block flagPA 4 z ⊢@{IProp GF} status flagPA 2 := block_congr hz
    simp only [State.own,owns,Span.own,returned]
    iintro ⟨Hr,Hs,Hd,Hf,_⟩
    iexists r
    iframe Hr Hs
    isplit
    · ipureintro; exact ⟨hs,hg⟩
    isplitl [Hd]
    · iapply hd $$ Hd
    iapply hf $$ Hf
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => contradiction

theorem release (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs : Bytes) (hr : check r xs = true) :
    path (GF := GF) cpu c testPC
      iprop(gprFile cpu (acquired r) ∗ block floor 0x30d0 xs ∗
        block isaPA 16 (fun _ => 0) ∗ status flagPA 1)
      releaseRows Cpus.savedPC (returned (r.get 3) cpu xs) := by
  have h := observe_path_live cpu hc (k := 3) (by decide +kernel)
    (release_check r xs hr) (sound cpu xs (r.get 3))
  refine h.consequence ?_ .rfl
  simp only [State.own, before, work, owns, Span.own]
  have he : status (GF := GF) flagPA 1 = block flagPA 4 (Publish.bytes 1) := rfl
  rw [he]
  iintro ⟨Hr,Hs,Hd,Hf⟩; iframe Hr Hs Hd Hf

end M0.KernelInit.Isa
