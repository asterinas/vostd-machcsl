import M0.Code.Advance
import M0.Boot.RegionCall
import M0.Runtime.Early.EarlySequence
import M0.Layout.DecodedAddress

/-! Stack allocation at the entry of parse_memory_regions. Each saved
register occupies its own doubleword. No initial stack bytes are assumed. -/

namespace M0.Regions
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def prologue : List Site :=
  rv_sites% KA.snapshot [KA.parse_memory_regions, (rv_pc% KA.parse_memory_regions [27])]

def frameRows := code prologue
def frameSP : Addr := KA.sp - 0x9300
def source : Addr := frameSP + 0x3108
def limit : Addr := source + 0x3000
def destination : Addr := frameSP + 0x18
def fillPC : Addr := rv_next% entry [27]

/-- The parser holds the base of the compiler's merged globals in s5.
Read that base from AUIPC and ADDI. The actual flag, header and tree
addresses are checked against DEVICE_TREE by the execution proofs. -/
def fdtAnchor := rv_addr% KA.snapshot
  [(rv_pc% KA.parse_memory_regions [42]), (rv_pc% KA.parse_memory_regions [44])]

/-- All readers must reach the same byte that publication initialized. -/
def fdtStatus := link_addr% (Rust.PostFdt.oncePA + KA.linked.offset)

def saved (r : RegMap) (xs : Bytes) : Bytes :=
  let xs := write xs 0xe68 8 (r.get 1)
  let xs := write xs 0xe60 8 (r.get 8)
  let xs := write xs 0xe58 8 (r.get 9)
  let xs := write xs 0xe50 8 (r.get 18)
  let xs := write xs 0xe48 8 (r.get 19)
  let xs := write xs 0xe40 8 (r.get 20)
  let xs := write xs 0xe38 8 (r.get 21)
  let xs := write xs 0xe30 8 (r.get 22)
  let xs := write xs 0xe28 8 (r.get 23)
  let xs := write xs 0xe20 8 (r.get 24)
  let xs := write xs 0xe18 8 (r.get 25)
  let xs := write xs 0xe10 8 (r.get 26)
  let xs := write xs 0xe08 8 (r.get 27)
  xs

def frameRegs (r : RegMap) : RegMap :=
  let r := r.set 2 (KA.sp - 0x3380)
  let r := ((r.set 12 0x6000).set 12 0x5f80).set 2 frameSP
  let r := (r.set 8 (r.get 11)).set 9 (r.get 10)
  let r := (((r.set 11 0x3000).set 10 0x3000).set 10 0x3108).set 10 source
  let r := (((r.set 12 0x3000).set 12 0x3020).set 22 (frameSP + 0x3020))
  r.set 11 limit

private theorem setup_check (r : RegMap) (m : Memory) :
    let q := r.set 2 (link_addr% (KA.sp - 0x3190))
    Early.run entry ⟨q, m⟩ (prologue.take 1) =
      some ((rv_next% entry [1]), ⟨q.set 2 (KA.sp - 0x3380), m⟩) := by
  dsimp only
  kernel_rfl

private theorem save_check (r : RegMap) (stack ro dt : Bytes) :
    let q := r.set 2 (KA.sp - 0x3380)
    Early.run (rv_next% entry [1]) ⟨q, startMem stack ro dt⟩ ((prologue.drop 1).take 13) =
      some ((rv_next% entry [14]), ⟨q, startMem (saved r stack) ro dt⟩) := by
  dsimp only
  unfold startMem
  simp only [prologue, List.drop, List.take]
  refine (run_store .sd 2 1 0x1e8 (KA.sp - 0x3380 + 0x1e8) (rv_next% entry [2]) 0xe68
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 8 0x1e0 (KA.sp - 0x3380 + 0x1e0) (rv_next% entry [3]) 0xe60
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 9 0x1d8 (KA.sp - 0x3380 + 0x1d8) (rv_next% entry [4]) 0xe58
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 18 0x1d0 (KA.sp - 0x3380 + 0x1d0) (rv_next% entry [5]) 0xe50
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 19 0x1c8 (KA.sp - 0x3380 + 0x1c8) (rv_next% entry [6]) 0xe48
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 20 0x1c0 (KA.sp - 0x3380 + 0x1c0) (rv_next% entry [7]) 0xe40
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 21 0x1b8 (KA.sp - 0x3380 + 0x1b8) (rv_next% entry [8]) 0xe38
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 22 0x1b0 (KA.sp - 0x3380 + 0x1b0) (rv_next% entry [9]) 0xe30
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 23 0x1a8 (KA.sp - 0x3380 + 0x1a8) (rv_next% entry [10]) 0xe28
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 24 0x1a0 (KA.sp - 0x3380 + 0x1a0) (rv_next% entry [11]) 0xe20
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 25 0x198 (KA.sp - 0x3380 + 0x198) (rv_next% entry [12]) 0xe18
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 26 0x190 (KA.sp - 0x3380 + 0x190) (rv_next% entry [13]) 0xe10
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  refine (run_store .sd 2 27 0x188 (KA.sp - 0x3380 + 0x188) (rv_next% entry [14]) 0xe08
    (by rfl) (by rfl) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ?_
  rfl

private theorem tail_check (r : RegMap) (m : Memory) :
    let q := (r.set 10 (link_addr% (KA.sp - 0x3148))).set 11 dtb
    Early.run (rv_next% entry [14]) ⟨q.set 2 (link_addr% (KA.sp - 0x3380)), m⟩ (prologue.drop 14) =
      some (fillPC, ⟨frameRegs q, m⟩) := by
  dsimp only
  kernel_rfl

theorem frame_check (r : RegMap) (stack ro dt : Bytes) (h : ready r) :
    Early.run entry ⟨r, startMem stack ro dt⟩ prologue =
      some (fillPC, ⟨frameRegs r, startMem (saved r stack) ro dt⟩) := by
  have h₀ := setup_check r (startMem stack ro dt)
  have h₁ := tail_check r (startMem (saved r stack) ro dt)
  simp only [show r.set 2 (link_addr% (KA.sp - 0x3190)) = r from set_known r _ _ h.2.1] at h₀
  simp only [show r.set 10 (link_addr% (KA.sp - 0x3148)) = r from
    set_known r _ _ h.2.2.2.2.1, set_known r _ _ h.2.2.2.2.2.1] at h₁
  rw [show prologue = prologue.take 1 ++ ((prologue.drop 1).take 13 ++ prologue.drop 14) by rfl,
    run_append, h₀, Option.bind_some, run_append, save_check, Option.bind_some]
  exact h₁

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def framed (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (stack : Bytes), ⌜ready r ∧ bootGP r⌝ ∗
    State.own cpu ⟨frameRegs r, startMem (saved r stack) ro dt⟩

theorem enter (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt : Bytes) :
    path (GF := GF) cpu c entry (initial cpu ro dt)
      frameRows fillPC (framed cpu ro dt) := by
  unfold frameRows
  intro img ho
  unfold initial resumeAt framed
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, H, HΦ⟩
  icases H with ⟨%r, %stack, %hr, Hs⟩
  have he := Early.run_path cpu c hc _ _ _ _ _ (frame_check r stack ro dt hr.1) img ho
  unfold resumeAt at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs
  iintro Hc Hclk Hp Ht Hs
  iapply HΦ $$ Hc Hclk Hp Ht
  iexists r, stack
  iframe Hs
  ipureintro
  exact hr

end M0.Regions
