import M0.Code.Advance
import M0.Runtime.Early.EarlyPreserve
import M0.Runtime.Init.Logger.Command.Spec

/-! Check both guards and the stores in their binary order. The LR/SC
retry loop and the ABI call to the parser are separate subproofs. -/
namespace M0.Logger.Command
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early M0.Rust.PostFdt

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

def prepare : List Site := rv_sites% KA.initSnapshot
  [start, (rv_pc% KA.ostdInit [14]), slowCall, slowRet,
   KA.cmdSlow, (rv_pc% KA.cmdSlow [11])]

def address (r : RegMap) := (r.set 10 (PcRel.upper start KA.cmdOnce)).set 10 KA.cmdOnce
def entering (r : RegMap) :=
  let a := ((address r).set 11 0).set 12 2
  let b := (a.set 10 (PcRel.upper slowCall KA.cmdOnce)).set 10 KA.cmdOnce
  (b.set 1 (PcRel.upper (rv_next% slowCall [2]) KA.cmdSlow)).set 1 slowRet

def prepared (r : RegMap) :=
  let a := (((entering r).set 2 sp).set 8 KA.cmdOnce).set 13 255
  let b := ((a.set 10 KA.cmdOnce).set 11 (KA.cmdOnce <<< 3)).set 12 1
  (b.set 13 255).set 14 1

/-- The scratch span stays local. Only its saved return address
is needed by the caller to justify the indirect jump. -/
private def seen (ok : RegMap → Bytes → Bool) (t : State) :=
  match t.mem with
  | a :: rest =>
    if checkWord a.base KernelInit.floor && a.len == scratchSize && ok t.regs a.bytes
    then some rest else none
  | _ => none

private theorem observed {pc pf : Addr} {s : State} {xs : List Site} {mem : Memory}
    (ok : RegMap → Bytes → Bool)
    (h : observe pc s xs pf (seen ok) = some mem) :
    ∃ r ys, Early.run pc s xs = some (pf,⟨r,scratch ys :: mem⟩) ∧ ok r ys = true := by
  unfold observe at h
  cases he : Early.run pc s xs with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨p,q,m⟩ := p
    simp only [he,checkWord_eq] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    subst p
    match m with
    | [] => contradiction
    | ⟨a,n,ys⟩ :: rest =>
      simp only [seen] at h
      split at h
      case isFalse => contradiction
      rename_i hq
      simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at hq
      obtain ⟨⟨rfl,rfl⟩,hok⟩ := hq
      exact ⟨q,ys,congrArg (fun v => some (pf, State.mk q (scratch ys :: v)))
        (Option.some.inj h), hok⟩

def enterOK (r : RegMap) (xs : Bytes) :=
  checkWord (r.get 2) sp && checkWord (r.get 8) KA.cmdOnce &&
  checkWord (r.get 10) KA.cmdOnce && checkWord (r.get 13) 255 && checkWord (r.get 14) 1 &&
  checkWord (read xs raOffset 8) slowRet

theorem guard (r : RegMap) (xs : Bytes) (hs : r.get 2 = KernelInit.linked.second) :
    ∃ q ys, Early.run start (before r xs) prepare =
      some (ex.start, ⟨q, scratch ys :: cache 0⟩) ∧ enterOK q ys = true := by
  have check : observe start (before (r.set 2 KernelInit.linked.second) xs)
      prepare ex.start (seen enterOK) = some (cache 0) := by kernel_rfl
  rw [set_known r 2 _ hs] at check
  exact observed enterOK check

def acquired (r : RegMap) := ex.regs (prepared r) 0 0
def argSites : List Site := rv_sites% KA.initSnapshot [acquiredPC, callPC]
def infoRegs (r : RegMap) := (r.set 11 (PcRel.upper acquiredPC infoBase)).set 11 infoBase
def checked (r : RegMap) := ((infoRegs (acquired r)).set 10 2).set 9 2
def arguments (r : RegMap) (ptr len : Addr) := ((checked r).set 10 ptr).set 11 len

theorem load (r : RegMap) (vs : Bytes) :
    ∃ q, Early.run acquiredPC ⟨r,argsMem vs⟩ argSites =
      some (callPC, ⟨q,argsMem vs⟩) ∧ checkWord (q.get 9) 2 = true := by
  have h : observe acquiredPC ⟨r,argsMem vs⟩ argSites callPC
      (fun t => if checkWord (t.regs.get 9) 2 then some t.mem else none) = some (argsMem vs) := by
    kernel_rfl
  unfold observe at h
  cases he : Early.run acquiredPC ⟨r,argsMem vs⟩ argSites with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨p,q,m⟩ := p
    simp only [he,checkWord_eq] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    split at h
    case isFalse => contradiction
    rename_i hq
    obtain rfl := Option.some.inj h
    subst p
    exact ⟨q,rfl,(checkWord_eq _ _).mpr hq⟩

def releaseSites : List Site := rv_sites% KA.initSnapshot
  [afterCall, (rv_pc% KA.cmdSlow [43]), slowRet, (rv_next% slowRet [1]), levelPC, setupPC]

def publishing (r : RegMap) :=
  let a := (r.set 11 packed).set 10 (KA.cmdOnce+1)
  (a.set 12 (packed >>> 8)).set 13 (packed >>> 16)

def restored (r : RegMap) (s0 s1 : Addr) :=
  ((((publishing r).set 1 slowRet).set 8 s0).set 9 s1).set 2 KernelInit.linked.second

def exitOK (r : RegMap) (cmd : Bytes) :=
  checkWord (r.get 2) KernelInit.linked.second && checkWord (r.get 10) 8 &&
    (List.range 4).all fun i => cmd i == cached i

def inspect (s : State) : Option Memory :=
  match s.mem with
  | a :: b :: rest =>
    if checkWord a.base KernelInit.floor && a.len == scratchSize &&
       checkWord b.base pa && b.len == 4 && exitOK s.regs b.bytes then some rest else none
  | _ => none

theorem release (q : RegMap) (xs vs : Bytes)
    (hs : q.get 2 = sp) (h8 : q.get 8 = KA.cmdOnce) (h9 : q.get 9 = 2)
    (hra : read xs raOffset 8 = slowRet) :
    ∃ t ys cmd, Early.run afterCall ⟨parsed (q.set 1 afterCall),
      scratch xs :: ⟨pa,4,Publish.bytes 1⟩ :: argsMem vs⟩ releaseSites =
      some (setupPC, ⟨t,scratch ys :: ⟨pa,4,cmd⟩ :: argsMem vs⟩) ∧ exitOK t cmd = true := by
  have h : observe afterCall ⟨parsed ((((q.set 2 sp).set 8 KA.cmdOnce).set 9 2).set 1 afterCall),
      scratch (write xs raOffset 8 slowRet) :: ⟨pa,4,Publish.bytes 1⟩ :: argsMem vs⟩
      releaseSites setupPC inspect = some (argsMem vs) := by kernel_rfl
  rw [set_known q _ _ hs, set_known q _ _ h8, set_known q _ _ h9, ← hra, write_same] at h
  unfold observe at h
  cases he : Early.run afterCall ⟨parsed (q.set 1 afterCall),
      scratch xs :: ⟨pa,4,Publish.bytes 1⟩ :: argsMem vs⟩ releaseSites with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨p,t,m⟩ := p
    simp only [he,checkWord_eq] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    subst p
    match m with
    | [] | [_] => contradiction
    | ⟨a,n,ys⟩ :: ⟨b,k,cmd⟩ :: rest =>
      simp only [inspect] at h
      split at h
      case isFalse => contradiction
      rename_i hq
      simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq,and_assoc] at hq
      obtain ⟨rfl,rfl,rfl,rfl,ok⟩ := hq
      have eq := Option.some.inj h
      subst rest
      exact ⟨t,ys,cmd,rfl,ok⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem acquire (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)
    (hp : r.get 10 = KA.cmdOnce) (hm : r.get 13 = 255) (ho : r.get 14 = 1) :
    path (GF := GF) cpu c ex.start iprop(gprFile cpu r ∗ status pa 0)
      exchangeRows acquiredPC iprop(gprFile cpu (ex.regs r 0 0) ∗ status pa 1) := by
  have h := mask r
  rw [set_known r 13 _ hm, set_known r 14 _ ho] at h
  exact ex.acquire r cpu c hc hp h

end M0.Logger.Command
