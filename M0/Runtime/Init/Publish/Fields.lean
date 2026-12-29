import M0.Runtime.Early.EarlySequence
import M0.Runtime.Init.Publish.Rows
import M0.Layout.AddressPair
import M0.Layout.PcRel

/-! Last stores into the on-stack EarlyBootInfo. The parser-produced
memory region payload is arbitrary. Show exactly which bytes survive
and which fields are filled before publication. -/

namespace M0.Publish
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def init (r : RegMap) : RegMap :=
  (((r.set 2 stack).set 8 Copy.infoDst).set 9 flag).set 18 (KA.sp - 0x180)

/-- The compiler materializes the seven-byte slice with two interleaved
instructions. Read the target from the same verified instruction words. -/
def sourcePair : AddressPair.Pair :=
  ⟨rv_row% KA.snapshot [(rv_pc% KA.infoSlow [104])], rv_row% KA.snapshot [(rv_pc% KA.infoSlow [106])]⟩
def sourceAddress := AddressPair.target sourcePair start

def fields (r : RegMap) (xs : Bytes) : Bytes :=
  let xs := write xs 0x3040 8 sourceAddress
  let xs := write xs 0x3048 8 7
  let xs := write xs 0x3050 8 (r.get 21)
  let xs := write xs 0x3058 8 (r.get 20)
  let xs := write xs 0x3060 8 (r.get 22)
  let xs := write xs 0x3068 8 (r.get 23)
  write (write xs 0 8 0) 40 8 0

theorem payload (r : RegMap) (xs : Bytes) (i : Nat) (hlo : 48 ≤ i) (hhi : i < 0x3040) :
    fields r xs i = xs i := by
  simp only [fields, Early.write]
  repeat' rw [ite_eq_right (by omega)]

def stored (r : RegMap) : RegMap :=
  let r := ((init r).set 10 (AddressPair.intermediate sourcePair start)).set 11 7
  r.set 10 sourceAddress

def call (r : RegMap) : RegMap :=
  let r := (stored r).set 12 0x3000
  let r := ((r.set 12 0x3070).set 11 Copy.infoSrc).set 10 Copy.infoDst
  (r.set 1 (PcRel.upper (rv_pc% KA.infoSlow [119]) KA.memcpy)).set 1 Copy.infoRet

def single (a : Addr) (n : Nat) (xs : Bytes) : Memory := [⟨a, n, xs⟩]

private theorem head_check (r : RegMap) (xs : Bytes) :
    Early.run start ⟨init r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩ (prepare.take 3) =
      some ((rv_pc% KA.infoSlow [107]), ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩) := by
  kernel_rfl

theorem store_one (pc npc : Addr) (r : RegMap) (a : Addr) (n : Nat) (xs : Bytes)
    (ops : List Site) (off : Nat) (kind : Store) (v : BitVec (8 * kind.width))
    (i : Site) (rs rt : Reg) (k : BitVec 12) (hops : ops = [i])
    (hp : pc = i.pc) (ha : i.act = .store kind rs rt k)
    (hn : i.row.npc i.pc = npc)
    (hl : legal (effective r rs k) kind.width = true)
    (hc : (Span.mk a n (fun _ => 0)).covers (physical (effective r rs k)) kind.width = true)
    (ho : (Span.mk a n (fun _ => 0)).offset (physical (effective r rs k)) = off)
    (hv : kind.value (r.get rt) = v) :
    Early.run pc ⟨r, single a n xs⟩ ops =
      some (npc, ⟨r, single a n (write xs off kind.width v)⟩) := by
  subst ops v
  unfold single
  rw [run_store kind rs rt k (effective r rs k) npc off hp ha hn rfl hl hc ho]
  rfl

private theorem address (r : RegMap) (rs : Reg) (k : BitVec 12) (offset : Addr)
    (ok : rs = 18 ∨ rs = 2)
    (delta : (if rs = 18 then (0x180 : Addr) else 0x3190) - BitVec.signExtend 64 k = offset) :
    effective (stored r) rs k = KA.sp - offset := by
  have h : (stored r).get rs = KA.sp - (if rs = 18 then (0x180 : Addr) else 0x3190) := by
    rcases ok with rfl | rfl <;> rfl
  unfold effective
  rw [h, ← delta]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.neg_add]

private theorem field0 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [107]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 3).take 1) =
      some ((rv_pc% KA.infoSlow [108]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x3040 8 sourceAddress)⟩) := by
  have e : effective (stored r) 18 64 = (KA.sp - 0x140) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [107]) (rv_pc% KA.infoSlow [108]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 3).take 1) 0x3040 .sd sourceAddress (prepare[3]'(by decide +kernel)) 18 10 64
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem field1 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [108]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 4).take 1) =
      some ((rv_pc% KA.infoSlow [109]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x3048 8 7)⟩) := by
  have e : effective (stored r) 18 72 = (KA.sp - 0x138) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [108]) (rv_pc% KA.infoSlow [109]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 4).take 1) 0x3048 .sd 7 (prepare[4]'(by decide +kernel)) 18 11 72
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem field2 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [109]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 5).take 1) =
      some ((rv_pc% KA.infoSlow [110]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x3050 8 (r.get 21))⟩) := by
  have e : effective (stored r) 18 80 = (KA.sp - 0x130) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [109]) (rv_pc% KA.infoSlow [110]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 5).take 1) 0x3050 .sd (r.get 21) (prepare[5]'(by decide +kernel)) 18 21 80
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem field3 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [110]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 6).take 1) =
      some ((rv_pc% KA.infoSlow [111]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x3058 8 (r.get 20))⟩) := by
  have e : effective (stored r) 18 88 = (KA.sp - 0x128) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [110]) (rv_pc% KA.infoSlow [111]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 6).take 1) 0x3058 .sd (r.get 20) (prepare[6]'(by decide +kernel)) 18 20 88
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem field4 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [111]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 7).take 1) =
      some ((rv_pc% KA.infoSlow [112]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x3060 8 (r.get 22))⟩) := by
  have e : effective (stored r) 18 96 = (KA.sp - 0x120) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [111]) (rv_pc% KA.infoSlow [112]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 7).take 1) 0x3060 .sd (r.get 22) (prepare[7]'(by decide +kernel)) 18 22 96
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem field5 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [112]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 8).take 1) =
      some ((rv_pc% KA.infoSlow [113]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x3068 8 (r.get 23))⟩) := by
  have e : effective (stored r) 18 104 = (KA.sp - 0x118) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [112]) (rv_pc% KA.infoSlow [113]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 8).take 1) 0x3068 .sd (r.get 23) (prepare[8]'(by decide +kernel)) 18 23 104
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem field6 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [113]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 9).take 1) =
      some ((rv_pc% KA.infoSlow [114]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x0 8 0)⟩) := by
  have e : effective (stored r) 2 16 = (KA.sp - 0x3180) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [113]) (rv_pc% KA.infoSlow [114]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 9).take 1) 0x0 .sd 0 (prepare[9]'(by decide +kernel)) 2 0 16
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem field7 (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [114]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩
      ((prepare.drop 10).take 1) =
      some ((rv_pc% KA.infoSlow [115]), ⟨stored r,
        single (KA.stackTop - 0x3180) Copy.infoSize (write xs 0x28 8 0)⟩) := by
  have e : effective (stored r) 2 56 = (KA.sp - 0x3158) :=
    address r _ _ _ (by decide) (by decide +kernel)
  exact store_one (rv_pc% KA.infoSlow [114]) (rv_pc% KA.infoSlow [115]) (stored r) (KA.stackTop - 0x3180) Copy.infoSize xs
    ((prepare.drop 10).take 1) 0x28 .sd 0 (prepare[10]'(by decide +kernel)) 2 0 56
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

private theorem tail_check (r : RegMap) (xs : Bytes) :
    Early.run (rv_pc% KA.infoSlow [115]) ⟨stored r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩ (prepare.drop 11) =
      some (Copy.entry, ⟨call r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩) := by
  kernel_rfl

theorem check (r : RegMap) (xs : Bytes) :
    Early.run start ⟨init r, single (KA.stackTop - 0x3180) Copy.infoSize xs⟩ prepare =
      some (Copy.entry, ⟨call r, single (KA.stackTop - 0x3180) Copy.infoSize (fields r xs)⟩) := by
  rw [← List.take_append_drop 3 prepare, run_append, head_check, Option.bind_some]
  rw [← List.take_append_drop 1 (prepare.drop 3), run_append, field0, Option.bind_some,
    List.drop_drop]
  rw [← List.take_append_drop 1 (prepare.drop 4), run_append, field1, Option.bind_some,
    List.drop_drop]
  rw [← List.take_append_drop 1 (prepare.drop 5), run_append, field2, Option.bind_some,
    List.drop_drop]
  rw [← List.take_append_drop 1 (prepare.drop 6), run_append, field3, Option.bind_some,
    List.drop_drop]
  rw [← List.take_append_drop 1 (prepare.drop 7), run_append, field4, Option.bind_some,
    List.drop_drop]
  rw [← List.take_append_drop 1 (prepare.drop 8), run_append, field5, Option.bind_some,
    List.drop_drop]
  rw [← List.take_append_drop 1 (prepare.drop 9), run_append, field6, Option.bind_some,
    List.drop_drop]
  rw [← List.take_append_drop 1 (prepare.drop 10), run_append, field7, Option.bind_some,
    List.drop_drop]
  exact tail_check r (fields r xs)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem oneBlock (cpu : CPU) (r : RegMap) (a : Addr) (n : Nat) (xs : Bytes) :
    State.own (GF := GF) cpu ⟨r, single a n xs⟩ ⊣⊢
      iprop(gprFile cpu r ∗ block a n xs) := by
  simp only [State.own, single, owns, Span.own]
  constructor
  · iintro ⟨Hr, Hx, _⟩
    iframe Hr Hx
  · iintro ⟨Hr, Hx⟩
    iframe Hr Hx

variable (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
include hc

theorem prepare_path (r : RegMap) (xs : Bytes) :
    path (GF := GF) cpu c start
      iprop(gprFile cpu (init r) ∗ block (KA.stackTop - 0x3180) Copy.infoSize xs)
      (code prepare) Copy.entry
      iprop(gprFile cpu (call r) ∗ block (KA.stackTop - 0x3180) Copy.infoSize (fields r xs)) :=
  (Early.run_path cpu c hc _ _ _ _ _ (check r xs)).consequence
    (oneBlock ..).2 (oneBlock ..).1

def finished (r : RegMap) (xs : Bytes) :=
  Copy.returned (call r) (read (fields r xs) (Copy.infoSize - 8) 8)

theorem copy_path (r : RegMap) (xs ys : Bytes) :
    path (GF := GF) cpu c start
      iprop(gprFile cpu (init r) ∗ block (KA.stackTop - 0x3180) Copy.infoSize xs ∗
        block (KA.highPA KA.earlyInfo) Copy.infoSize ys)
      (code prepare ++ Copy.rows) Copy.infoRet
      iprop(gprFile cpu (finished r xs) ∗ block (KA.stackTop - 0x3180) Copy.infoSize (fields r xs) ∗
        block (KA.highPA KA.earlyInfo) Copy.infoSize (fields r xs)) := by
  have hm := Copy.info cpu hc (call r) (fields r xs) ys rfl rfl rfl rfl
  refine ((prepare_path cpu hc r xs).frame (block (KA.highPA KA.earlyInfo) Copy.infoSize ys)).consequence ?_ ?_ |>.append hm
  · iintro ⟨Hr, Hs, Hd⟩
    iframe Hr Hs Hd
  · iintro ⟨⟨Hr, Hs⟩, Hd⟩
    iframe Hr Hs Hd

end M0.Publish
