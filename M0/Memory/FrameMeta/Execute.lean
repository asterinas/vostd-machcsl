import M0.Memory.FrameMeta.Scan
import M0.Runtime.Init.Publication

/-! Combine the replayed scans, the serial lock and the call to
core::fmt::write. The original table, logger state and caller stack
remain available to later continuations. -/
namespace M0.FrameMeta
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early
open M0.Rust.PostFdt M0.Regions.Normalize M0.KernelInit

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def extraRows := scanRows ++ logRows

def fmtRegs (r : RegMap) := (finish formatPC ⟨acquired r,[]⟩ formatSites).regs

def arguments (r : RegMap) (b : BootConfig := bootConfig) : Prop :=
  r.get 1 = KA.writeLog + 0xe4 ∧ r.get 2 = logSP ∧ bootGP r ∧
  r.get 8 = KA.serialPort ∧ r.get 9 = 0 ∧ r.get 18 = b.limit ∧
  r.get 10 = KA.serialPort + 2 ∧ r.get 11 = KA.roStart + 0x3798 ∧
  r.get 12 = KA.roStart + 0xaec ∧ r.get 13 = logSP + 0x28

theorem format (b : BootConfig) (r : RegMap) (ha : r.get 8 = KA.serialPort) (hs : r.get 2 = logSP)
    (hg : bootGP r) (hi : r.get 18 = b.limit) :
    Early.run formatPC ⟨acquired r,[]⟩ formatSites = some (KA.fmtWrite,⟨fmtRegs r,[]⟩) ∧
      arguments (fmtRegs r) b := by
  let q := (((r.set 8 KA.serialPort).set 2 logSP).set 3 KA.cpuLocal).set 18 b.limit
  have h : Early.run formatPC ⟨acquired q,[]⟩ formatSites = some (KA.fmtWrite,⟨fmtRegs q,[]⟩) ∧
      arguments (fmtRegs q) b := by
    dsimp only [q]
    unfold arguments bootGP
    repeat' first | apply And.intro | kernel_rfl
  dsimp only [q] at h
  rw [set_known r _ _ ha, set_known r _ _ hs, set_known r _ _ hg, set_known r _ _ hi] at h
  exact h

def stackFacts (xs : Bytes) (b : BootConfig := bootConfig) : Prop :=
  read xs 0x2f70 8 = trackedStart b ∧ read xs 0x2f78 8 = b.limit ∧
  read xs 0x2f80 8 = trackedStart b ∧
  read xs 0x2f68 8 = resumePC ∧ read xs 0x30c8 8 = KA.ostdInit + 0xf6 ∧
  formatRecord xs = true

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

def atFmt (cpu : CPU) (ro dt : Bytes) (b : BootConfig := bootConfig) : IProp GF := iprop%
  ∃ (r : RegMap) (xs : Bytes), ⌜arguments r b ∧ stackFacts xs b⌝ ∗
    State.own cpu ⟨r, work xs (Logger.levels ro dt)⟩ ∗ Rust.port 0x102

def borrowed (vs : Bytes) : IProp GF := iprop%
  block (KA.highPA KA.earlyInfo) Copy.infoSize vs ∗ status earlyPA 2 ∗
    Bss.zeroRange (Logger.logPA + 1) globalPA

theorem ownership (vs ro dt : Bytes) :
    owns (GF := GF) (tail vs ro dt) =
      iprop(block (KA.highPA KA.earlyInfo) Copy.infoSize vs ∗ status earlyPA 2 ∗
        Bss.zeroRange (Logger.logPA + 1) globalPA ∗ Rust.port 2 ∗ owns (Logger.levels ro dt)) := rfl

include hc

theorem call (b : BootConfig) (r : RegMap) (ha : r.get 8 = KA.serialPort) (hs : r.get 2 = logSP)
    (hg : bootGP r) (hi : r.get 18 = b.limit) :
    path (GF := GF) cpu c csrPC iprop(gprFile cpu r ∗ Rust.port 2)
      logRows KA.fmtWrite iprop(gprFile cpu (fmtRegs r) ∗ Rust.port 0x102) := by
  have h := (Early.run_path cpu c hc _ _ _ _ _ (format b r ha hs hg hi).1).consequence
    (A := gprFile cpu (acquired r)) (B := gprFile cpu (fmtRegs r))
    (by simp only [State.own,owns]; iintro H; iframe H)
    (by simp only [State.own,owns]; iintro ⟨H,_⟩; iexact H)
  exact (lock cpu hc r ha).append (h.frame _)

theorem report (b : BootConfig) (vs ro dt : Bytes) :
    path (GF := GF) cpu c csrPC
      (stopped cpu (tail vs ro dt) (withReg 3 Reset.primaryGP (checkFor b)))
      logRows KA.fmtWrite iprop(atFmt cpu ro dt b ∗ borrowed vs) := by
  intro img ho
  unfold resumeAt stopped
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨%r,%xs,%hr,H⟩,HΦ⟩
  obtain ⟨hx,hg⟩ := withReg_eq.mp hr
  obtain ⟨lo,hi,copy⟩ := bounds (b := b) hx
  simp only [checkFor, Bool.and_eq_true, checkWord_eq, _root_.and_assoc] at hx
  obtain ⟨_,hs,ha,_,hm,hra,_,_,_,hret,hrecord⟩ := hx
  have hgp : bootGP r := beq_iff_eq.mp hg
  have h := call cpu hc b r ha hs hgp hm img ho
  unfold resumeAt at h
  have he : owns (GF := GF) (work xs (tail vs ro dt)) =
      iprop(block floor 0x30d0 xs ∗ owns (tail vs ro dt)) := rfl
  unfold State.own
  rw [he, ownership]
  icases H with ⟨Hr,Hs,Hv,Hd,Hz,Hport,Hm⟩
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr Hport
  iintro Hc Hclk Hp Ht ⟨Hr,Hport⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  unfold atFmt borrowed
  iframe Hv Hd Hz
  iexists fmtRegs r, xs
  have hs' : owns (GF := GF) (work xs (Logger.levels ro dt)) =
      iprop(block floor 0x30d0 xs ∗ owns (Logger.levels ro dt)) := rfl
  rw [State.own,hs']
  iframe Hr Hs Hm Hport
  ipureintro
  exact ⟨(format b r ha hs hgp hm).2,lo,hi,copy,hra,hret,hrecord⟩

/-- A successful scan of any supplied table suffices for the whole
reporting path. Neither the log lock nor the call uses the bank size. -/
theorem ScanOK.toFormat {b : BootConfig} {rs : List Region} (ok : ScanOK b rs)
    (r : RegMap) (xs vs ro dt : Bytes)
    (ha : r.get 1 = KA.ostdInit + 0xf6) (hs : r.get 2 = KernelInit.linked.second)
    (hg : bootGP r) (hv : encodes (slice vs 0x38) rs) :
    path (GF := GF) cpu c KA.frameMeta (State.own cpu ⟨r,work xs (tail vs ro dt)⟩)
      extraRows KA.fmtWrite iprop(atFmt cpu ro dt b ∗ borrowed vs) :=
  (ok.execute cpu hc r xs vs ro dt ha hs hg hv).append (report cpu hc b vs ro dt)

theorem execute (r : RegMap) (xs vs ro dt : Bytes)
    (ha : r.get 1 = KA.ostdInit + 0xf6) (hs : r.get 2 = KernelInit.linked.second)
    (hg : bootGP r) (hv : describes vs) :
    path (GF := GF) cpu c KA.frameMeta (State.own cpu ⟨r,work xs (tail vs ro dt)⟩)
      extraRows KA.fmtWrite iprop(atFmt cpu ro dt ∗ borrowed vs) :=
  linkedScan.toFormat cpu hc r xs vs ro dt ha hs hg hv

end M0.FrameMeta
