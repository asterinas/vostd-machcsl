import M0.Runtime.Init.KernelInit.Live

/-! With one processor OSTD returns without allocating a secondary
CPU's local area. Even this fast path saves and restores ten registers. -/
namespace M0.Processors.Bsp
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


open KernelInit

def startPC := rv_pc% KA.ostdInit [32]
def retPC := rv_pc% KA.ostdInit [40]

def program : List Site := rv_sites% KA.initSnapshot
  [(rv_pc% KA.ostdInit [32]), (rv_pc% KA.ostdInit [35]),
   (rv_pc% KA.ostdInit [36]), (rv_pc% KA.ostdInit [40]),
   KA.copyBsp, (rv_pc% KA.copyBsp [13]),
   (rv_pc% KA.copyBsp [84]), (rv_pc% KA.copyBsp [96])]

def rows := code program

/-- Copying the BSP area alone covers exactly the single-hart fast path. -/
theorem single_hart : bootConfig.harts = 1 := by decide

theorem count : rows.length = 32 := by decide +kernel

def check (r : RegMap) (_ : Bytes) :=
  checkWord (r.get 2) linked.second && checkWord (r.get 8) 1

theorem certificate (r : RegMap) (xs : Bytes) (hs : r.get 2 = linked.second)
    (ht : r.get 10 = 1) (hn : r.get 11 = 1) :
    observe startPC ⟨r,work xs []⟩ program retPC (observeFrame check) = some [] := by
  have h : observe startPC ⟨((r.set 2 linked.second).set 10 1).set 11 1,work xs []⟩
      program retPC (observeFrame check) = some [] := by kernel_rfl
  rw [set_known r _ _ hs, set_known r _ _ ht, set_known r _ _ hn] at h
  exact h

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [CurCtx] in
theorem keeps_gp : keeps 3 program = true := by decide +kernel

theorem execute (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs : Bytes) (hs : r.get 2 = linked.second)
    (ht : r.get 10 = 1) (hn : r.get 11 = 1)
    (P : Addr → Bool) (hp : P (r.get 3) = true) :
    path (GF := GF) cpu c startPC (State.own cpu ⟨r,work xs []⟩) rows retPC
      (stopped cpu [] (withReg 3 P check)) :=
  observe_path cpu c hc _ _ _ _ _ _ _
    (observe_live (P := P) keeps_gp hp (certificate r xs hs ht hn)) (frameSound cpu [] _)

end M0.Processors.Bsp
