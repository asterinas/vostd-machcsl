import M0.Code.Advance
import M0.Boot.RustEntry
import M0.Runtime.Early.EarlyStart
import M0.Code.InitImage
import MachCSL.WpSmodeLh

/-! Reuse the bootstrap SIE invariant and the serial word left by
the first console write. The lock is the second byte of that word. -/
namespace M0.FrameMeta
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def csrPC := rv_pc% KA.writeLog [47]
def setupPC := rv_pc% KA.writeLog [52]
def shiftPC := rv_pc% KA.writeLog [57]
def atomicPC := rv_pc% KA.writeLog [58]
def formatPC := rv_pc% KA.writeLog [67]

def csrRows := rv_code% KA.initSnapshot [(rv_pc% KA.writeLog [47]), (rv_pc% KA.writeLog [50])]
def setupSites : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.writeLog [52]), (rv_pc% KA.writeLog [57])]
def atomicRows := rv_code% KA.initSnapshot [(rv_pc% KA.writeLog [57]), (rv_pc% KA.writeLog [62])]
def formatSites : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.writeLog [67]), (rv_pc% KA.writeLog [75])]

def lockRows := (csrRows ++ code setupSites) ++ atomicRows
def logRows := lockRows ++ code formatSites

def prepared (r : RegMap) :=
  ((((r.set 11 (KA.serialPort + 1)).set 10 1).set 10 8).set 12 1).set 11 KA.serialPort

def locked (r : RegMap) :=
  (((r.set 12 0x100).set 13 2).set 13 0).set 13 0

def acquired (r : RegMap) := locked (prepared (r.set 9 0))

theorem setup (r : RegMap) (ha : r.get 8 = KA.serialPort) :
    Early.run setupPC ⟨r,[]⟩ setupSites = some (shiftPC,⟨prepared r,[]⟩) := by
  have h : Early.run setupPC ⟨r.set 8 KA.serialPort,[]⟩ setupSites =
      some (shiftPC,⟨prepared (r.set 8 KA.serialPort),[]⟩) := by kernel_rfl
  rw [set_known r _ _ ha] at h
  exact h

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

theorem interrupt (r : RegMap) :
    path (GF := GF) cpu c csrPC (gprFile cpu r) csrRows setupPC
      (gprFile cpu (r.set 9 0)) := by
  let a := r.set 9 (lowerMstatus c.mstatus)
  have h := execSpecF_csrr_sstatus (GF := GF) cpu (DFrac.own 1) c false hc.hok.1
    csrPC (rv_next% csrPC [1]) 9 (by decide) r
  have h1 := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c (rv_next% csrPC [1]) (rv_next% csrPC [2])
    2#12 9 9 (by decide) a
  rw [show a.get 9 = lowerMstatus c.mstatus by rfl, show BitVec.signExtend 64 2#12 = 2#64 by
    decide, Rust.sie_clear hc, show a.set 9 0 = r.set 9 0 from RegMap.set_set_same ..] at h1
  have h2 := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (rv_next% csrPC [2]) (rv_next% csrPC [3])
    8 9 0 (by decide) .BEQ (r.set 9 0) (by decide +kernel)
  rw [show bcond .BEQ ((r.set 9 0).get 9) ((r.set 9 0).get 0) = true by rfl,
    ite_eq_left (by decide)] at h2
  unfold csrRows
  refine step hc (h.frameL _) ?_
  refine step hc (h1.frameL _) ?_
  exact step (pc' := setupPC) hc (h2.frameL _) (done cpu _ _ _)

theorem takeLock (r : RegMap) (ha : r.get 11 = KA.serialPort)
    (hs : r.get 10 = 8) (hv : r.get 12 = 1) :
    path (GF := GF) cpu c shiftPC iprop(gprFile cpu r ∗ Rust.port 2)
      atomicRows formatPC iprop(gprFile cpu (locked r) ∗ Rust.port 0x102) := by
  let r1 := r.set 12 0x100
  let r2 := r1.set 13 2
  let r3 := r2.set 13 0
  have ha' : r1.get 11 = KA.serialPort := ha
  have amo := execSpecF_amoor_w_aqMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    atomicPC (rv_next% atomicPC [1]) 13 11 12 (by decide) r1 Rust.serialPA 2#32
    (by rw [ha']; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [ha']; exact translate cpu hc _ _ _ (.inr (.inr (.inr (.inl rfl)))))
  rw [show r1.get 12 = 0x100 by rfl, show BitVec.signExtend 64 2#32 = 2 by decide,
    show BitVec.setWidth 32 (0x100 : Addr) ||| 2#32 = 0x102 by decide] at amo
  unfold atomicRows
  refine step (pc' := atomicPC) hc (Rust.regWrite
    (execSpecF_sllw cpu _ c _ _ 12 12 10 (by decide) r) 0x100
    (by rw [hs,hv]; decide +kernel)) ?_
  refine step hc amo ?_
  refine step (pc' := (rv_next% atomicPC [2])) hc (Rust.regWrite
    (execSpecF_srlw_raw cpu _ c _ _ 13 13 10 (by decide) r2) 0
    (by rw [show r2.get 10 = 8 from hs, show r2.get 13 = 2 by rfl]; decide +kernel)) ?_
  refine step (pc' := (rv_next% atomicPC [3])) hc (Rust.regWrite
    (execSpecF_andi cpu _ c _ _ 0xff 13 13 (by decide) r3) 0
    (by rw [show r3.get 13 = 0 by rfl]; decide +kernel)) ?_
  exact step (pc' := formatPC) hc
    (((execSpecF_btype cpu _ c (rv_next% atomicPC [3]) (rv_next% atomicPC [4]) 0x14 13 0 (by decide)
      .BEQ (locked r) (by decide +kernel)).frame _).frameL _) (done cpu _ _ _)

theorem lock (r : RegMap) (ha : r.get 8 = KA.serialPort) :
    path (GF := GF) cpu c csrPC iprop(gprFile cpu r ∗ Rust.port 2)
      lockRows formatPC iprop(gprFile cpu (acquired r) ∗ Rust.port 0x102) := by
  have h := (Early.run_path cpu c hc _ _ _ _ _ (setup (r.set 9 0) ha)).consequence
    (A := gprFile cpu (r.set 9 0)) (B := gprFile cpu (prepared (r.set 9 0)))
    (by simp only [State.own,owns]; iintro H; iframe H)
    (by simp only [State.own,owns]; iintro ⟨H,_⟩; iexact H)
  exact (((interrupt cpu hc r).append h).frame _).append
    (takeLock cpu hc _ rfl rfl rfl)

end M0.FrameMeta
