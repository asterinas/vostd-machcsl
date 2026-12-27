import M0.Runtime.Init.CpuLocal.Address
import M0.Runtime.Init.Processors

/-! Reach the first CPU-local SW from reset. Its effective address
depends on gp. This cutpoint keeps the dependence explicit. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000


namespace CpuLocal
def beginPC := KA.ostdInit + 0x98
def storePC := KA.ostdInit + 0xb6
def extraRows := testAt beginPC ++ addressAt (beginPC + 8)
def allRows := Processors.allRows ++ extraRows

theorem placed : Placement (beginPC + 8) KA.cpuLocal KA.currentCpu :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def before (r : RegMap) := atStore (r.set 10 0) KA.cpuLocal KA.currentCpu

def ready (r : RegMap) :=
  r.get 2 = KernelInit.linked.second ∧ r.get 8 = 1 ∧
  r.get 10 = address (r.get 3) KA.cpuLocal KA.currentCpu

theorem target {r : RegMap} (h : ready r) (hgp : r.get 3 = KA.cpuLocal) :
    r.get 10 = KA.currentCpu := by
  rw [h.2.2, hgp, primary]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def stoppedWith (P : Addr → Bool) (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (xs : Bytes), ⌜ready r ∧ P (r.get 3) = true⌝ ∗
    State.own cpu ⟨r, KernelInit.work xs (Logger.levels ro dt)⟩

def stopped := stoppedWith (GF := GF) Reset.primaryGP

theorem point (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) :
    path (GF := GF) cpu c beginPC (gprFile cpu r) extraRows storePC
      (gprFile cpu (before r)) := by
  have h := interrupt cpu hc r (pc := beginPC)
    ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact h.append (locate cpu hc _ placed)

theorem executeWith (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (P : Addr → Bool) (ro dt : Bytes) :
    path (GF := GF) cpu c Processors.Bsp.retPC (Processors.doneWith P cpu ro dt)
      allRows storePC (stoppedWith P cpu ro dt) := by
  rw [show Processors.Bsp.retPC = beginPC from rfl]
  intro img ho
  unfold resumeAt Processors.doneWith KernelInit.stopped stoppedWith State.own
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨%r,%xs,%hr,Hr,Hm⟩,HΦ⟩
  obtain ⟨hr,hgp⟩ := KernelInit.withReg_eq.mp hr
  simp only [Processors.Bsp.check,Bool.and_eq_true,checkWord_eq] at hr
  have h := path_subset (ys := allRows) (point cpu hc r)
    (fun _ hx => List.mem_append.mpr (Or.inr hx)) img ho
  unfold resumeAt at h
  iapply h
  iframe Hw Hc Hclk Hp Ht Hr
  iintro Hc Hclk Hp Ht Hr
  iapply HΦ $$ Hc Hclk Hp Ht
  iexists before r,xs
  iframe Hr Hm
  ipureintro; exact ⟨⟨hr.1,hr.2,rfl⟩,hgp⟩

end CpuLocal

def cpuLocalPCs := processorsPCs ++ CpuLocal.extraRows.map Prod.fst

theorem cpuLocal_count : cpuLocalPCs.length = 4159 ∧ cpuLocalPCs.Nodup :=
  ⟨by decide +kernel, (fresh_sound 0 _ (by decide +kernel)).1⟩

namespace Reset

theorem cpuLocal_free : ∀ a ∈ unread CpuLocal.extraRows [], afterProcessors.free a.toNat :=
  afterProcessors.freshBytes [(phys KA.ostdInit + 0x98, 0x20)] _ _
    (by decide +kernel) (by decide +kernel)

structure CpuLocalInput (img : Image) (data : Fdt.Header) : Prop extends ProcessorsInput img data where
  ptrCode : codeOK img CpuLocal.extraRows = true
  ptrLayout : img.codeLayout CpuLocal.extraRows = true

theorem CpuLocalInput.extension {img : Image} {data : Fdt.Header} (h : CpuLocalInput img data) :
    Extension img afterProcessors Processors.allRows CpuLocal.extraRows :=
  ⟨h.toProcessorsInput.extension.checked, h.ptrCode, h.ptrLayout,
    ⟨[], (by intro a ha; contradiction), cpuLocal_free⟩⟩

def afterCpuLocal := afterProcessors.takeRows CpuLocal.extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def cpuLocalPrefix (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ afterCpuLocal CpuLocal.allRows CpuLocal.storePC
    (CpuLocal.stopped (GF := GF) hart (roBytes img) (fun i => data (40 + i)))
    (loggerFrame data (σ.regs hart))

theorem witness_cpuLocal (img : Image) (hc : img.FdtCode) (hl : img.FdtLayout)
    (hcode : codeOK img PostFdt.rows = true) (hlayout : img.postFdtLayoutOK = true)
    (data : Fdt.Header) (ha : Fdt.Accepts data) (h : CpuLocalInput img data) (g : GState) :
    cpuLocalPrefix (GF := GF) img data (bootWitness (boot img data) g).m := by
  have hp := witness_processors (GF := GF) img hc hl hcode hlayout data ha h.toProcessorsInput g
  unfold processorsPrefix at hp
  refine hp.next hl.fits witness h.extension ?_
  intro c hk
  exact CpuLocal.executeWith hart hk primaryGP _ _

end Reset
end M0
