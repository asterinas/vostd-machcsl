import M0.Runtime.Allocation.Source
import M0.Runtime.Init.Logger.Setup

/-! At the allocator return, use the now-published early information
to invoke the linked command-line callback. Its two input words are
read at their actual addresses and may carry arbitrary values. -/

namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report M0.Rust.PostFdt

set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

def configRegs (r : RegMap) :=
  let s := ((r.set 10 (Logger.start + 0x36000)).set 11 0x3000).set 18 KA.earlyInfo
  s.set 11 (KA.earlyInfo + 0x3000)
def checked (r : RegMap) := ((configRegs r).set 10 2).set 12 2
def command (r : RegMap) (a n : PAddr) :=
  let s := ((checked r).set 10 a).set 11 n
  Logger.parsed ((s.set 1 (Logger.callPC + 0x17000)).set 1 Logger.afterCall)

variable {b : BootConfig} {m : Memory} {r : RegMap}

theorem byte {a : PAddr} (sep : View.separated m) (h : Word m a 4 2) : Word m a 1 2 := by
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
      decide +kernel
    have skip : s.covers a 4 ≠ true := by
      intro full
      apply hit
      simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at full ⊢
      omega
    exact (cons_word hit).mpr (ih ((cons_word skip).mp h)
      (fun s hs => whole _ (List.mem_cons_of_mem _ hs)))

theorem checkInfo {allowHigh : Bool} (p : Plan b allowHigh) (h : Word m earlyPA 1 2) (r : RegMap) :
    program.step b.ram Logger.start ⟨r,m⟩ = some (KA.ostdInit+0x34,⟨checked r,m⟩) := by
  have eq : program.step b.ram Logger.start ⟨r,m⟩ =
      (Act.run (KA.ostdInit+0x26) (KA.ostdInit+0x2a) ⟨configRegs r,m⟩
        (.load .lb 10 11 0x70) b.ram).bind (suffixRun b2 5 b.ram) := by kernel_rfl
  rw [eq, load (op := .lb) (r := configRegs r) (d := 10) (rs := 11) (k := 0x70)
    (va := KA.earlyInfo + 0x3070) (a := earlyPA) (by rfl) (by rfl)
    (p.legal (KA.earlyInfo + 0x3070) 1) h (by decide), Option.bind_some]
  rfl

theorem parse {allowHigh : Bool} (p : Plan b allowHigh) (mem : Space b m) (h : Word m earlyPA 4 2) (r : RegMap) :
    ∃ a n, program.run b.ram Logger.start ⟨r,m⟩ 3 = some (Logger.afterCall,⟨command r a n,m⟩) := by
  obtain ⟨a,ha⟩ := hasInside (a := Report.info+0x3050) (n := 8) mem.after
    (by unfold View.Interval.inside; decide +kernel)
  obtain ⟨n,hn⟩ := hasInside (a := Report.info+0x3058) (n := 8) mem.after
    (by unfold View.Interval.inside; decide +kernel)
  refine ⟨a,n, first (checkInfo p (byte mem.sep h) r) ?_⟩
  have eq : program.step b.ram (KA.ostdInit+0x34) ⟨checked r,m⟩ =
      (Act.run (KA.ostdInit+0x34) (KA.ostdInit+0x36) ⟨checked r,m⟩
        (.load .ld 10 11 0x50) b.ram).bind (suffixRun b3 1 b.ram) := by kernel_rfl
  have rest : suffixRun b3 1 b.ram (KA.ostdInit+0x36,⟨(checked r).set 10 a,m⟩) =
      (Act.run (KA.ostdInit+0x36) (KA.ostdInit+0x38) ⟨(checked r).set 10 a,m⟩
        (.load .ld 11 11 0x58) b.ram).bind (suffixRun b3 2 b.ram) := by kernel_rfl
  rw [Replay.Program.run, eq, load (op := .ld) (r := checked r) (d := 10) (rs := 11) (k := 0x50)
    (va := KA.earlyInfo+0x3050) (a := Report.info+0x3050) (by rfl) (by rfl)
    (p.legal (KA.earlyInfo+0x3050) 8) ha (by decide), Option.bind_some]
  have finish : suffixRun b3 1 b.ram (KA.ostdInit+0x36,⟨(checked r).set 10 a,m⟩) =
      suffixRun b3 2 b.ram (KA.ostdInit+0x38,⟨((checked r).set 10 a).set 11 n,m⟩) := by
    rw [rest,load (op := .ld) (r := (checked r).set 10 a) (d := 11) (rs := 11) (k := 0x58)
      (va := KA.earlyInfo+0x3058) (a := Report.info+0x3058) (by rfl) (by rfl)
      (p.legal (KA.earlyInfo+0x3058) 8) hn (by decide), Option.bind_some]
    rfl
  change (suffixRun b3 1 b.ram (KA.ostdInit+0x36,⟨(checked r).set 10 a,m⟩)).bind _ = _
  rw [finish]
  rfl

end M0.Runtime.Allocation.Log
