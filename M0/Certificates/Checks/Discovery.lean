import M0.Certificates.Checks.Discovery.Code
import M0.Certificates.Checks.Instance

/-! Project the memory-node lookup onto the original guarded evaluator.
The independent decoder must locate the same tuple. Unsupported layouts
retain the per-file execution check. -/
namespace M0.Runtime.Reloc.Pattern.Discovery
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

open Geometry
local instance : Stack.Window := Stack.Window.deep

variable {p : Params} {img : Image} {dt : File}

theorem setup (p : Params) (xs : List (Reg × Addr)) (r : Bank) :
    Bank.eval p (xs.foldl (fun (s : Bank) x => s.set x.1 (.literal x.2)) r) =
    xs.foldl (fun (s : Regs) x => s.set x.1 (.lit x.2)) (r.eval p) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,List.foldl_cons,ih,Bank.set_eval,Bank.literal]

theorem initial (p : Params) : start.eval p = Discover.start := by
  unfold State.eval start Discover.start
  erw [setup p ParseMemory.final Arg.reg]
  rfl

def observed (img : Image) (dt : File) (p : Params) :=
  let d := Discover.data img dt
  Probe.accepts reads p (Family.scanMask dt) d && path.valid p (Family.scanMask dt) d

theorem execute (obs : observed img dt p = true) :
    ∃ t, Family.run (Family.scanMask dt) (Discover.data img dt)
      KA.fdtMemory Discover.start count = some (DecodeStart.pc,t.eval p) ∧ Final t := by
  have ok := code
  unfold checked at ok
  generalize count = n at ok ⊢
  split at ok
  · contradiction
  rename_i pc t hit
  obtain ⟨ret,ans⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨obs,valid⟩ := Bool.and_eq_true_iff.mp obs
  have rr := Path.run_ok (u := room) rfl obs valid hit
  rw [beq_iff_eq.mp ret,initial] at rr
  exact ⟨t,rr,of_decide_eq_true ans⟩

theorem atEnd {t : State} (p : Params) (loc : DecodeRoute.offset dt = some (456+p.delta (.afterField .platform)))
    (wide : Fdt.memoryWidths dt = .wide) (ans : Final t) : Discover.Answer dt (t.eval p) := by
  obtain ⟨regs,gp,ptr,len,addr,size⟩ := ans
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨nz,value⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp regs j hj)
    refine Bool.and_eq_true_iff.mpr ⟨nz,decide_eq_true ?_⟩
    simp only [State.eval,Bank.get_eval,of_decide_eq_true value,Bank.literal]
  · rw [State.eval,Bank.get_eval,gp]; rfl
  · simp only [State.eval,lookup_ok p ptr,loc,Option.getD_some,Arg.eval,Word.eval,Ascii.idx,BitVec.ofNat_add]
    rfl
  all_goals simp only [State.eval,lookup_ok p len,lookup_ok p addr,lookup_ok p size,Bank.literal,wide]; rfl

def fits (img : Image) (dt : File) : Bool :=
  match parameters dt 0 (Fdt.word dt 12 - namesBase) 0 0 0 0 0 0 with
  | none => false
  | some p => DecodeRoute.offset dt == some (456+p.delta (.afterField .platform)) &&
      (Fdt.memoryWidths dt == .wide && observed img dt p)

theorem fits_ok (ok : fits img dt = true) : Family.discover img dt count = true := by
  unfold fits at ok
  split at ok <;> try contradiction
  rename_i p _
  simp only [Bool.and_eq_true] at ok
  obtain ⟨loc,wide,obs⟩ := ok
  obtain ⟨_,exec,ans⟩ := execute obs
  have result := atEnd p (beq_iff_eq.mp loc) (beq_iff_eq.mp wide) ans
  unfold Family.discover
  generalize count = n at exec ⊢
  rw [exec]
  exact Bool.and_eq_true_iff.mpr ⟨by simp,decide_eq_true result⟩

def guarded (img : Image) (dt : File) : Bool :=
  fits img dt || Family.discover img dt count

theorem guarded_eq (img : Image) (dt : File) : guarded img dt = Family.discover img dt count := by
  unfold guarded
  cases ok : fits img dt with
  | false => rfl
  | true => rw [fits_ok ok]

end M0.Runtime.Reloc.Pattern.Discovery
