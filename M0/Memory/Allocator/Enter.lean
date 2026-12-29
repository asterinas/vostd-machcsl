import M0.Code.Advance
import M0.Runtime.Init.KernelInit.Stack
import M0.Memory.Allocator.Sites
import MachCSL.WpMappedMemAmo

/-! Call the early allocator, set up its stack and perform the atomic OR
on the lock. The instruction sees a zero word from the cleared BSS. -/
namespace M0.Allocator
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open M0.Mapped.Prologue M0.Rust.PostFdt

def callPC := rv_pc% KA.ostdInit [6]
def retPC := rv_next% callPC [2]
def sp := KA.sp - 0x150
def lockPA := KA.highPA KA.allocator
def lockPC := rv_pc% KA.allocatorInit [9]
def checkPC := rv_pc% KA.allocatorInit [10]

def pair : Call.Pair :=
  ⟨rv_row% KA.initSnapshot [callPC],
   rv_row% KA.initSnapshot [rv_next% callPC [1]]⟩

def frame : Frame 0xa0 where
  adjust := rv_row% KA.initSnapshot [KA.allocatorInit]
  saves :=
    [save 0xa0 (rv_row% KA.initSnapshot [(rv_pc% KA.allocatorInit [1])]) 1 0x98,
     save 0xa0 (rv_row% KA.initSnapshot [(rv_pc% KA.allocatorInit [2])]) 8 0x90,
     save 0xa0 (rv_row% KA.initSnapshot [(rv_pc% KA.allocatorInit [3])]) 9 0x88,
     save 0xa0 (rv_row% KA.initSnapshot [(rv_pc% KA.allocatorInit [4])]) 18 0x80,
     save 0xa0 (rv_row% KA.initSnapshot [(rv_pc% KA.allocatorInit [5])]) 19 0x78]
  decoded := rfl
  immediate := by decide +kernel

def setup : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.allocatorInit [6]), (rv_pc% KA.allocatorInit [9])]

def atomic : Switch.Code :=
  rv_code% KA.initSnapshot [(rv_pc% KA.allocatorInit [9]), (rv_pc% KA.allocatorInit [10])]

def pushRows := Call.rows pair callPC ++ frame.rows KA.allocatorInit
def enterRows := pushRows ++ (code setup ++ atomic)

def pushed (r : RegMap) := KernelInit.push r callPC sp
def stored (r : RegMap) := KernelInit.store frame r callPC sp

def prepared (r : RegMap) : RegMap :=
  (((r.set 8 (PcRel.upper (rv_pc% KA.allocatorInit [6]) KA.allocator)).set 8 KA.allocator).set 10 1)

def acquired (r : RegMap) := (prepared (pushed r)).set 11 0

theorem presence (r : RegMap) (xs : Bytes) :
    checkWord (read (stored r xs) 0x98 8) retPC = true := by kernel_rfl

theorem setup_check (r : RegMap) :
    Early.run (rv_pc% KA.allocatorInit [6]) ⟨r, []⟩ setup = some (lockPC, ⟨prepared r, []⟩) := by
  kernel_rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

theorem lock (r : RegMap) :
    path (GF := GF) cpu c lockPC iprop(gprFile cpu (prepared r) ∗ status lockPA 0)
      atomic checkPC iprop(gprFile cpu ((prepared r).set 11 0) ∗ status lockPA 1) := by
  have ha : (prepared r).get 8 = KA.allocator := rfl
  have h := execSpecF_amoor_w_aqMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    lockPC checkPC 11 8 10 (by decide) (prepared r) lockPA 0
    (by rw [ha]; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [ha]; exact translate cpu hc _ _ _ (.inr (.inr (.inr (.inl rfl)))))
  rw [show (prepared r).get 10 = 1 by rfl] at h
  unfold atomic
  exact step hc h (done cpu _ _ _)

theorem enter (r : RegMap) (hs : r.get 2 = KernelInit.linked.second) (xs : Bytes) :
    path (GF := GF) cpu c callPC iprop((gprFile cpu r ∗ block (phys sp) 0xa0 xs) ∗ status lockPA 0)
      enterRows checkPC
      iprop((gprFile cpu (acquired r) ∗ status lockPA 1) ∗ block (phys sp) 0xa0 (stored r xs)) := by
  have hp : Call.Placed pair callPC KA.allocatorInit :=
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,by decide +kernel⟩
  have h := KernelInit.pushFrame cpu hc (f := frame) r sp xs ⟨rfl,rfl,rfl,rfl⟩ hp
    (by decide +kernel) (by rw [hs]; decide +kernel) (by decide +kernel)
  rw [show frame.exitPC KA.allocatorInit = (rv_pc% KA.allocatorInit [6]) by decide +kernel] at h
  have hi := (Early.run_path cpu c hc _ _ _ _ _ (setup_check (pushed r))).consequence
    (A := gprFile cpu (pushed r)) (B := gprFile cpu (prepared (pushed r)))
    (by simp only [State.own,owns]; iintro H; iframe H)
    (by simp only [State.own,owns]; iintro ⟨H,_⟩; iexact H)
  have he := (hi.frame _).append (lock cpu hc (pushed r))
  refine (h.frame _).append ((he.frame _).consequence ?_ .rfl)
  unfold pushed stored
  iintro ⟨⟨Hr,Hs⟩,Hf⟩
  iframe Hr Hf Hs

end M0.Allocator
