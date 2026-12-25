import M0.ArgsResult

/-! The optional initramfs result has a zero discriminant for this input.
The branch skips the address arithmetic and reaches parse_memory_regions
with a pointer to its output slot and the physical DTB address. -/

namespace M0.Regions
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def entry : Addr := 0xffffffff8025f582

def sites : List Site := [
  baseAt 0xffffffff80258c8a 0x000b3503 (.load .ld 10 22 0),
  shortAt 0xffffffff80258c8e 0x3503cd05 (.C_BEQZ (28, .Cregidx 2))
    (.core (.simple (.branch .BEQ 10 0 56))),
  shortAt 0xffffffff80258cc6 0x85ce4b01 (.C_LI (0, .Regidx 22)) (.core (.simple (.addi 22 0 0))),
  shortAt 0xffffffff80258cc8 0x00a885ce (.C_MV (.Regidx 11, .Regidx 19)) (.core (.simple (.add 11 0 19))),
  shortAt 0xffffffff80258cca 0x709700a8 (.C_ADDI4SPN (.Cregidx 2, 18)) (.core (.simple (.addi 10 2 72))),
  baseAt 0xffffffff80258ccc 0x00007097 (.core (.simple (.auipc 1 7))),
  baseAt 0xffffffff80258cd0 0x8b6080e7 (.core (.jalr 1 1 2230))]

def rows := code sites

def packed (r : RegMap) : RegMap :=
  ((r.set 2 0xffffffff80241e70).set 19 0x87e00000).set 22 0xffffffff80244ef0

def called (r : RegMap) : RegMap :=
  let r := (((r.set 10 0).set 22 0).set 11 0x87e00000).set 10 0xffffffff80241eb8
  (r.set 1 0xffffffff8025fccc).set 1 0xffffffff80258cd4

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
  r.get 1 = 0xffffffff80258cd4 ∧ r.get 2 = 0xffffffff80241e70 ∧
  r.get 8 = 0xffffffff8028c540 ∧ r.get 9 = 0xffffffff8028f5b0 ∧
  r.get 10 = 0xffffffff80241eb8 ∧ r.get 11 = dtb ∧
  r.get 18 = 0xffffffff80244e80 ∧ r.get 19 = dtb ∧
  r.get 20 = 0 ∧ r.get 21 = 1 ∧ r.get 22 = 0

theorem call_args (r : RegMap) (h : Args.returned r) : ready (called r) :=
  let ⟨_, hs, h8, h9, h18, h19, h20, h21, _⟩ := h
  ⟨rfl, hs, h8, h9, rfl, rfl, h18, h19, h20, h21, rfl⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def initial (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (stack : Bytes), ⌜ready r⌝ ∗ State.own cpu ⟨r, startMem stack ro dt⟩

theorem call (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt : Bytes) :
    path (GF := GF) cpu c Args.returnPC (Args.result cpu ro dt)
      rows entry (initial cpu ro dt) := by
  unfold rows
  intro img ho
  unfold Args.result resumeAt initial
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, H, HΦ⟩
  icases H with ⟨%r, %stack, %hr, Hs⟩
  have he := Early.run_path cpu c hc _ _ _ _ _ (call_check r stack ro dt hr.1 hr.2) img ho
  unfold resumeAt at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs
  iintro Hc Hclk Hp Ht Hs
  iapply HΦ $$ Hc Hclk Hp Ht
  iexists (called r), stack
  iframe Hs
  ipureintro
  exact call_args r hr.1

end M0.Regions
