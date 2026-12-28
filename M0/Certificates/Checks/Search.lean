import M0.Certificates.Checks.ISA.LeadReads
import M0.Certificates.Checks.Sound
import M0.Certificates.Checks.Instance

/-! The processor count search through the point before the iterator
copy. It shares observations with ISA initialization but has different
saved registers, stack bounds and postconditions. -/
namespace M0.Runtime.Reloc.Pattern.Search
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

open Allocation Allocation.Processors Node.Cpus

def start : State :=
  ⟨((((Bank.set Arg.reg 1 (.literal Buffer.startPC)).set 2 (.literal sp)).set
    8 (.literal Buffer.src)).set 10 (.literal (sp+8))).set 11 (.literal KA.deviceTree),[]⟩

def room (k : Nat) := decide (k < 0x3db0)

/-- This search checks the first CPU's begin-node token. Do not constrain its
unit address, properties or the rest of the child subtree. -/
def path : Path := .root (Stack.addr 15296) 238 382 390 629 .plain

def reads : Footprint :=
  let keep := fun (q : Probe) => match q.addr with
    | .ptr w => !(w.axis == .afterField .platform && 540 ≤ w.low.toNat)
    | _ => true
  path.reads ⟨ISA.Lead.slot,ISA.Lead.reads.buckets.map (·.filter keep)⟩

def count := 2526

def Final (t : State) : Prop :=
  t.regs.get 2 = .literal sp ∧ t.regs.get 3 = .reg 3 ∧ t.regs.get 8 = .literal Buffer.src ∧
  lookup 0x3d60 8 t.cells = some (.ptr ⟨.afterField .platform,536⟩) ∧
  lookup 0x3d68 8 t.cells = some (.lit ⟨.roomAfter .platform,namesBase - 536⟩) ∧
  lookup 0x3d80 8 t.cells = some (.literal KA.deviceTree) ∧
  lookup 0x3d88 8 t.cells = some (.ptr ⟨.afterField .platform,488⟩) ∧
  lookup 0x3d90 8 t.cells = some (.lit ⟨.roomAfter .platform,namesBase - 488⟩) ∧
  lookup 0x3da8 1 t.cells = some (.literal 0)

instance (t : State) : Decidable (Final t) := by unfold Final; infer_instance

def checked : Bool :=
  match path.run reads room KA.cpus start count with
  | none => false
  | some (pf,t) => pf == Buffer.startPC && decide (Final t)

set_option maxHeartbeats 48000000 in
theorem code : checked = true := by kernel_rfl

variable {p : Params} {img : Image} {dt : File} {r : Child.Route}

theorem initial (p : Params) : start.eval p = Enter.initial := by
  simp only [State.eval,start,Enter.initial,Bank.set_eval,Bank.literal,List.map_nil]
  erw [Bank.set_eval p Arg.reg,Bank.literal]
  rfl

def observed (img : Image) (dt : File) (p : Params) :=
  let d := Enter.data dt (roBytes img)
  Probe.accepts reads p (Family.scanMask dt) d && path.valid p (Family.scanMask dt) d

theorem execute (obs : observed img dt p = true) :
    ∃ t, Family.run (Family.scanMask dt) (Enter.data dt (roBytes img))
      KA.cpus Enter.initial count = some (Buffer.startPC,t.eval p) ∧ Final t := by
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

def Cursors (p : Params) (dt : File) (parent pos : Nat) : Prop :=
  Arg.eval p (.ptr ⟨.afterField .platform,536⟩) = Child.ptr dt pos ∧
  Arg.eval p (.lit ⟨.roomAfter .platform,namesBase - 536⟩) = Child.len dt pos ∧
  Arg.eval p (.ptr ⟨.afterField .platform,488⟩) = Child.ptr dt parent ∧
  Arg.eval p (.lit ⟨.roomAfter .platform,namesBase - 488⟩) = Child.len dt parent

instance (p : Params) (dt : File) (a b : Nat) : Decidable (Cursors p dt a b) := by
  unfold Cursors
  infer_instance

theorem atEnd {t : State} {a b : Nat} (ok : Cursors p dt a b) (ans : Final t) :
    Enter.Answer dt a b (t.eval p) := by
  obtain ⟨q,w,e,r⟩ := ok
  obtain ⟨ra,gp,src,i,j,k,l,m,n⟩ := ans
  simp only [Enter.Answer,State.eval,Bank.get_eval,ra,gp,src,Bank.literal,lookup_ok p i,
    lookup_ok p j,lookup_ok p k,lookup_ok p l,lookup_ok p m,lookup_ok p n,q,w,e,r]
  repeat' first | exact True.intro | rfl | constructor

def fits (img : Image) (dt : File) (parent pos n : Nat) : Bool :=
  match parameters dt 0 (Fdt.word dt 12 - namesBase) 0 0 0 0 0 0 with
  | none => false
  | some p => n == count && decide (Cursors p dt parent pos) &&
      observed img dt p

theorem fits_ok (ok : fits img dt r.children.parent r.children.start r.lookupBlocks = true) :
    Family.enter img dt r = true := by
  unfold fits at ok
  split at ok <;> try contradiction
  obtain ⟨pair,obs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨n,loc⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨_,exec,ans⟩ := execute obs
  rw [Family.enter,beq_iff_eq.mp n,exec]
  exact Bool.and_eq_true_iff.mpr ⟨by simp,decide_eq_true (atEnd (of_decide_eq_true loc) ans)⟩

def guarded (img : Image) (dt : File) (r : Child.Route) :=
  fits img dt r.children.parent r.children.start r.lookupBlocks || Family.enter img dt r

theorem guarded_eq (img : Image) (dt : File) (r : Child.Route) :
    guarded img dt r = Family.enter img dt r := by
  unfold guarded
  cases ok : fits img dt r.children.parent r.children.start r.lookupBlocks with
  | false => rfl
  | true => rw [fits_ok ok]

end M0.Runtime.Reloc.Pattern.Search
