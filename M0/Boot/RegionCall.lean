import M0.DeviceTree.Arguments.ArgsResult

/-! The optional initramfs result has a zero discriminant for this input.
The branch skips the address arithmetic and reaches parse_memory_regions
with a pointer to its output slot and the physical DTB address. -/

namespace M0.Regions
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def entry : Addr := KA.parse_memory_regions

def sites : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.infoSlow [81]), (rv_pc% KA.infoSlow [83]),
    (rv_pc% KA.infoSlow [99]), (rv_pc% KA.infoSlow [104])]

def rows := code sites

def packed (r : RegMap) : RegMap :=
  ((r.set 2 (KA.sp - 0x3190)).set 19 dtb).set 22 (KA.sp - 0x110)

def called (r : RegMap) : RegMap :=
  let r := (((r.set 10 0).set 22 0).set 11 dtb).set 10 (KA.sp - 0x3148)
  (r.set 1 (PcRel.upper (rv_pc% KA.infoSlow [102]) KA.parse_memory_regions)).set 1 (rv_pc% KA.infoSlow [104])

theorem check (r : RegMap) (stack ro dt : Bytes) :
    let m := startMem (write stack 0x3ef0 8 0) ro dt
    Early.run Args.returnPC ⟨packed r, m⟩ sites = some (entry, ⟨called (packed r), m⟩) := by
  dsimp only
  kernel_rfl

theorem call_check (r : RegMap) (stack ro dt : Bytes) (h : Args.returned r)
    (hw : read stack 0x3ef0 8 = 0) :
    Early.run Args.returnPC ⟨r, startMem stack ro dt⟩ sites =
      some (entry, ⟨called r, startMem stack ro dt⟩) := by
  obtain ⟨_, hs, _, _, _, hd, _, _, hp⟩ := h
  have hr : packed r = r := by
    simp only [packed, set_known r _ _ hs, set_known r _ _ hd, set_known r _ _ hp]
  have hm : write stack 0x3ef0 8 0 = stack := by rw [← hw, write_same]
  simpa only [hr, hm] using check r stack ro dt

def ready (r : RegMap) : Prop :=
  r.get 1 = (rv_pc% KA.infoSlow [104]) ∧ r.get 2 = (KA.sp - 0x3190) ∧
  r.get 8 = KA.earlyInfo ∧ r.get 9 = (KA.earlyInfo + 0x3070) ∧
  r.get 10 = (KA.sp - 0x3148) ∧ r.get 11 = dtb ∧
  r.get 18 = (KA.sp - 0x180) ∧ r.get 19 = dtb ∧
  r.get 20 = 0 ∧ r.get 21 = 1 ∧ r.get 22 = 0

theorem call_args (r : RegMap) (h : Args.returned r) : ready (called r) :=
  let ⟨_, hs, h8, h9, h18, h19, h20, h21, _⟩ := h
  ⟨rfl, hs, h8, h9, rfl, rfl, h18, h19, h20, h21, rfl⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def initial (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (stack : Bytes), ⌜ready r ∧ bootGP r⌝ ∗ State.own cpu ⟨r, startMem stack ro dt⟩

theorem call (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt : Bytes) :
    path (GF := GF) cpu c Args.returnPC (Args.result cpu ro dt)
      rows entry (initial cpu ro dt) := by
  unfold rows
  intro img ho
  unfold Args.result resumeAt initial
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, H, HΦ⟩
  icases H with ⟨%r, %stack, %hr, Hs⟩
  have he := Early.run_path cpu c hc _ _ _ _ _ (call_check r stack ro dt hr.1.1 hr.1.2) img ho
  unfold resumeAt at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs
  iintro Hc Hclk Hp Ht Hs
  iapply HΦ $$ Hc Hclk Hp Ht
  iexists (called r), stack
  iframe Hs
  ipureintro
  exact ⟨call_args r hr.1.1, hr.2⟩

end M0.Regions
