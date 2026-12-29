import M0.Runtime.Allocation.Source
import M0.Runtime.Init.Logger.Command.Proof

/-! Replay the cache miss, real stack stores and first LR/SC transition.
The only new read premise is the zero-initialized command-line cell. -/
namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report M0.Rust.PostFdt
open M0.Logger.Command

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

variable {b : BootConfig} {m : Memory} {r : RegMap} {allowHigh : Bool}

theorem byte {a : PAddr} {x : BitVec 32} (sep : View.separated m) (h : Word m a 4 x) :
    Word m a 1 (nthByte (n := 4) x 0) := by
  have whole := wholeWord sep (show Has m a 4 from ⟨_,h⟩)
  clear sep
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    by_cases hit : s.covers a 1 = true
    · have word := (head_word (whole s List.mem_cons_self hit)).mp h
      apply (head_word hit).mpr
      apply read_word
      intro j hj
      have hv := nth_read s.bytes (s.offset a) 4 j (by omega)
      change nthByte (s.read a 4) j = _ at hv
      rw [word] at hv
      rw [← hv,show j = 0 by omega]
      simp [nthByte]
    have skip : s.covers a 4 ≠ true := by
      intro full
      apply hit
      simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at full ⊢
      omega
    exact (cons_word hit).mpr (ih ((cons_word skip).mp h)
      (fun s hs => whole _ (List.mem_cons_of_mem _ hs)))

def saveRa (m : Memory) := put (stackPA + 24) 8 slowRet m
def saveS0 (r : RegMap) (m : Memory) := put (stackPA + 16) 8 (r.get 8) (saveRa m)
def frame (r : RegMap) (m : Memory) := put (stackPA + 8) 8 (r.get 9) (saveS0 r m)
def locked (r : RegMap) (m : Memory) := put pa 4 1 (frame r m)

theorem stackWrites (r : RegMap) (m : Memory) : Writes m (frame r m) (stackPA + 8) 24 := by
  refine ((Writes.store _ (stackPA+24) 8 slowRet).widen ?_ ?_).trans
    (((Writes.store _ (stackPA+16) 8 (r.get 8)).widen ?_ ?_).trans
      ((Writes.store _ (stackPA+8) 8 (r.get 9)).widen ?_ ?_))
  all_goals decide +kernel

structure Slots (r : RegMap) (m : Memory) : Prop where
  ra : Word m (stackPA + 24) 8 slowRet
  s0 : Word m (stackPA + 16) 8 (r.get 8)
  s1 : Word m (stackPA + 8) 8 (r.get 9)

theorem slots (mem : Space b m) (r : RegMap) : Slots r (frame r m) := by
  have a : Has m (stackPA+24) 8 := hasInside mem.high (by unfold View.Interval.inside; decide +kernel)
  have b : Has m (stackPA+16) 8 := hasInside mem.high (by unfold View.Interval.inside; decide +kernel)
  have c : Has m (stackPA+8) 8 := hasInside mem.high (by unfold View.Interval.inside; decide +kernel)
  refine ⟨other (other (same a _) ?_ _) ?_ _,other (same (b.put _ _ _) _) ?_ _,
    same ((c.put _ _ _).put _ _ _) _⟩
  all_goals decide +kernel

theorem miss (p : Plan b allowHigh) (mem : Space b m) (h : Word m pa 4 0) (r : RegMap) :
    program.run b.ram Logger.start ⟨r,m⟩ 2 = some (KA.cmdSlow,⟨entering r,m⟩) := by
  have eq : program.step b.ram Logger.start ⟨r,m⟩ =
      (Act.run (rv_pc% KA.ostdInit [10]) (rv_pc% KA.ostdInit [11]) ⟨address r,m⟩
        (.load .lb 11 10 0) b.ram).bind (suffixRun ostdInit_at8 3 b.ram) := by kernel_rfl
  rw [Replay.Program.run,eq,load (op := .lb) (r := address r) (d := 11) (rs := 10) (k := 0)
    (va := KA.cmdOnce) (a := pa) (by rfl) (by rfl) (p.legal KA.cmdOnce 1)
    (byte mem.sep h) (by decide), Option.bind_some]
  rfl

def pushed (r : RegMap) := (entering r).set 2 sp

theorem save (p : Plan b allowHigh) (mem : Space b m) (hs : r.get 2 = KernelInit.linked.second) :
    program.step b.ram KA.cmdSlow ⟨entering r,m⟩ =
      some (ex.start,⟨prepared r,frame r m⟩) := by
  have a : Has m (stackPA+24) 8 := hasInside mem.high (by unfold View.Interval.inside; decide +kernel)
  have b0 : Has m (stackPA+16) 8 := hasInside mem.high (by unfold View.Interval.inside; decide +kernel)
  have c : Has m (stackPA+8) 8 := hasInside mem.high (by unfold View.Interval.inside; decide +kernel)
  have first (r : RegMap) :
      let q := r.set 2 KernelInit.linked.second
      program.step b.ram KA.cmdSlow ⟨entering q,m⟩ =
        (Act.run (rv_pc% KA.cmdSlow [1]) (rv_pc% KA.cmdSlow [2]) ⟨pushed q,m⟩
          (.store .sd 2 1 24) b.ram).bind (suffixRun cmdSlow_at0 2 b.ram) := by dsimp only; kernel_rfl
  have start := first r
  dsimp only at start
  rw [set_known r _ _ hs] at start
  have second (u : Memory) : suffixRun cmdSlow_at0 2 b.ram ((rv_pc% KA.cmdSlow [2]),⟨pushed r,u⟩) =
      (Act.run (rv_pc% KA.cmdSlow [2]) (rv_pc% KA.cmdSlow [3]) ⟨pushed r,u⟩
        (.store .sd 2 8 16) b.ram).bind (suffixRun cmdSlow_at0 3 b.ram) := by kernel_rfl
  have third (u : Memory) : suffixRun cmdSlow_at0 3 b.ram ((rv_pc% KA.cmdSlow [3]),⟨pushed r,u⟩) =
      (Act.run (rv_pc% KA.cmdSlow [3]) (rv_pc% KA.cmdSlow [4]) ⟨pushed r,u⟩
        (.store .sd 2 9 8) b.ram).bind (suffixRun cmdSlow_at0 4 b.ram) := by kernel_rfl
  have done (u : Memory) : suffixRun cmdSlow_at0 4 b.ram ((rv_pc% KA.cmdSlow [4]),⟨pushed r,u⟩) =
      some (ex.start,⟨prepared r,u⟩) := by kernel_rfl
  rw [start, store (r := pushed r) (op := .sd) (rs := 2) (rt := 1) (k := 24)
    (va := sp+24) (a := stackPA+24) rfl rfl (p.legal (sp+24) 8) a, Option.bind_some,second,
    store (r := pushed r) (op := .sd) (rs := 2) (rt := 8) (k := 16)
      (va := sp+16) (a := stackPA+16) rfl rfl (p.legal (sp+16) 8) (b0.put _ _ _),Option.bind_some,third,
    store (r := pushed r) (op := .sd) (rs := 2) (rt := 9) (k := 8)
      (va := sp+8) (a := stackPA+8) rfl rfl (p.legal (sp+8) 8) ((c.put _ _ _).put _ _ _),
    Option.bind_some,done]
  rfl

theorem take (bank : RamBank) (cmd : Word m pa 4 0) (r : RegMap) :
    program.step bank ex.start ⟨prepared r,frame r m⟩ = some (acquiredPC,⟨Logger.Command.acquired r,locked r m⟩) := by
  have eq (u : Memory) : program.step bank ex.start ⟨prepared r,u⟩ =
      (access pa 4 (some 1) u).bind fun q =>
        if q.1 == 0 then some (acquiredPC, ⟨Logger.Command.acquired r,q.2⟩) else none := by kernel_rfl
  rw [eq,write_ok ((stackWrites r m).keep cmd (by decide +kernel))]
  rfl

end M0.Runtime.Allocation.Log
