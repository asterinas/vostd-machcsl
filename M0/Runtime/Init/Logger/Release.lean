import M0.Runtime.Early.EarlyPreserve
import M0.Runtime.Init.Logger.Setup

/-! Complete the single-writer path in set_logger. The log object is
part of file-backed .data. Its old contents can be arbitrary. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


def release : List Site := rv_sites% KA.initSnapshot [KA.setLogger + 0x16, KA.setLogger + 0x36]
def releaseRows := code release
def incoming (xs : Bytes) : Memory :=
  [⟨objectPA,16,xs⟩,⟨statePA,8,nthByte (n := 8) 1⟩]
def fields (xs ys : Bytes) : Prop :=
  read xs 0 8 = object ∧ read xs 8 8 = vtable ∧ read ys 0 8 = 2

def readyRegs (r : RegMap) : Prop :=
  r.get 2 = KernelInit.linked.second ∧ r.get 18 = KA.earlyInfo ∧ r.get 10 = 0

def input (r : RegMap) := parsed (r.set 1 afterCall)

def inspect (s : State) : Option Unit :=
  match s.mem with
  | [a,b] =>
    if checkWord (s.regs.get 2) KernelInit.linked.second &&
       checkWord (s.regs.get 18) KA.earlyInfo && checkWord (s.regs.get 10) 0 &&
       checkWord a.base objectPA && a.len == 16 &&
       checkWord b.base statePA && b.len == 8 &&
       checkWord (read a.bytes 0 8) object && checkWord (read a.bytes 8 8) vtable &&
       checkWord (read b.bytes 0 8) 2
    then some () else none
  | _ => none

theorem release_check (r : RegMap) (xs : Bytes)
    (hs : r.get 2 = KernelInit.linked.second) (hi : r.get 18 = KA.earlyInfo) :
    observe storesPC ⟨acquired (ready (input r)),incoming xs⟩ release retPC inspect =
      some () := by
  have h : observe storesPC
      ⟨acquired (ready (input ((r.set 2 KernelInit.linked.second).set 18 KA.earlyInfo))),
       incoming xs⟩ release retPC inspect = some () := by kernel_rfl
  rw [set_known r _ _ hs, set_known r _ _ hi] at h
  exact h

def initRows := exchangeRows ++ releaseRows
def preRows := code loadArgs ++ parseRows
def extraRows := preRows ++ (code setup ++ initRows)

theorem count : extraRows.length = 48 := by decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

def result (gp : Addr) (cpu : CPU) : IProp GF := iprop%
  ∃ (q : RegMap) (xs ys : Bytes), ⌜readyRegs q ∧ fields xs ys ∧ q.get 3 = gp⌝ ∗
    gprFile cpu q ∗ block objectPA 16 xs ∗ block statePA 8 ys

theorem sound (gp : Addr) (s : State) (hg : s.regs.get 3 = gp) (h : inspect s = some ()) :
    s.own (GF := GF) cpu ⊢ result gp cpu := by
  obtain ⟨r,m⟩ := s
  match m with
  | [⟨a,n,xs⟩,⟨b,k,ys⟩] =>
    simp only [inspect] at h
    split at h
    case isFalse => contradiction
    rename_i hh
    simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, and_assoc] at hh
    obtain ⟨hs,hi,hv,rfl,rfl,rfl,rfl,hf⟩ := hh
    simp only [State.own, owns, Span.own, result]
    iintro ⟨Hr,Hx,Hy,_⟩
    iexists r,xs,ys
    iframe Hr Hx Hy
    ipureintro; exact ⟨⟨hs,hi,hv⟩,hf,hg⟩
  | [] | [_] | _ :: _ :: _ :: _ => contradiction

include hc

theorem publish (r : RegMap) (xs : Bytes)
    (hs : r.get 2 = KernelInit.linked.second) (hi : r.get 18 = KA.earlyInfo) :
    path (GF := GF) cpu c enterPC iprop((gprFile cpu (ready (input r)) ∗ flag 0) ∗ block objectPA 16 xs)
      initRows retPC (result (r.get 3) cpu) := by
  have h := acquire cpu hc (ready (input r)) rfl rfl
  have g := observe_path_live cpu hc (k := 3) (by decide +kernel)
    (release_check r xs hs hi) (sound cpu (r.get 3))
  refine (h.frame _).append (g.consequence ?_ .rfl)
  simp only [State.own, incoming, owns, Span.own]
  rw [show block (GF := GF) statePA 8 (nthByte (n := 8) 1) = flag 1 from rfl]
  iintro ⟨⟨Hr,Hf⟩,Hx⟩
  iframe Hr Hf Hx

end M0.Logger
