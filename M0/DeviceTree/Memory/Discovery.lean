import M0.DeviceTree.Memory.Retained
import M0.Runtime.Geometry.DecodeInput

/-! Find the memory node and construct the four-word iterator consumed by
the big-endian decoder. The result is checked against the file offset
computed by the independent FDT parser. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Discover
open Geometry M0.Regions M0.Rust.PostFdt

local instance : Stack.Window := Stack.Window.deep

def data (img : Image) (dt : File) : Data :=
  ⟨Dtb.byte dt,dt.size,roBytes img,fun j => j < 0x6d10 || (0x9d20 ≤ j && j < 0x9e40),
    Enter.extra dt⟩

/-- The compiler copies a stack word whose contents are unknown. Use
the symbolic input slot for x1 to carry it. The actual link register
is known at entry and installed separately by ParseMemory.final. -/
def start : Model :=
  ⟨ParseMemory.final.foldl (fun r p => r.set p.1 (.lit p.2)) Regs.init,
    [⟨0x6c48,8,.reg 1⟩]⟩

def Answer (dt : File) (t : Model) : Prop :=
  (DecodeStart.initial.all fun (j,v) => j != 0 && decide (t.regs.get j = .lit v)) = true ∧
  t.regs.get 3 = .reg 3 ∧
  lookup 0x9d20 8 t.cells = some (.ptr (Ascii.idx ((DecodeRoute.offset dt).getD 0))) ∧
  lookup 0x9d28 8 t.cells = some (.lit (BitVec.ofNat 64 (Fdt.memoryWidths dt).length)) ∧
  lookup 0x9d30 8 t.cells = some (.lit (BitVec.ofNat 64 (Fdt.memoryWidths dt).address.count)) ∧
  lookup 0x9d38 8 t.cells = some (.lit (BitVec.ofNat 64 (Fdt.memoryWidths dt).size.count))

instance (dt : File) (t : Model) : Decidable (Answer dt t) := by
  unfold Answer
  infer_instance

/-- The lookup length belongs to the executable path. Different property
and node layouts can reach the same decoder with different lengths. -/
def check (img : Image) (dt : File) (steps : Nat) : Bool :=
  match run program (data img dt) KA.fdtMemory start steps with
  | none => false
  | some (pc,t) => pc == DecodeStart.pc && decide (Answer dt t)

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
  {e : Env} {r : RegMap} {st : Bytes} {m : Memory}

theorem outside {op : Load} {a : PAddr} {x : Value}
    (hit : Enter.extra dt a op = some x) :
    @inStack Stack.Window.initial a op.width ≠ true ∧ inStack a op.width ≠ true := by
  cases op <;> simp only [Enter.extra,record] at hit <;>
    try contradiction
  all_goals repeat' split at hit
  all_goals first | contradiction | subst a; decide +kernel

theorem access [platform : Board] (i : Input machine dt pa fw)
    (p : Allocation.Plan i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (base : e.base = location pa 0) :
    Access e (data img dt) i.config.ram (tail img pa dt) := by
  have pub : Node.PublishedFrom pa dt
      [⟨initRoPA,initRoSize,roBytes img⟩,⟨globalPA,56,Find.raw pa dt⟩] img := ⟨[],rfl⟩
  have f := files i ok mapped pub
  have linear : e.base = Rust.linearVA pa := by rw [base,location]; simp
  have desc := Enter.descriptor (ro := roBytes img) p linear f.reader
    (pub.globals i ok (fun _ => 0))
  have high : Stack.localBank.limit < pa.toNat := f.above
  have low : i.config.ram.base ≤ Stack.localBank.base := by
    simp only [Input.tailOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    have lo : i.config.ram.base ≤ i.config.kernelFloor := Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_trans lo ok.1.2) (by decide +kernel)
  have full : Slice dt 0 dt.size (Dtb.byte dt) := ⟨by simp,fun _ _ => by simp⟩
  refine Access.file i base full ⟨low,Nat.le_of_lt (Nat.lt_trans high i.placement)⟩ high
    mapped [⟨globalPA,56,Find.raw pa dt⟩] ?_
  intro st a op x hit
  obtain ⟨legal,v,word,val⟩ := desc st a op x hit
  obtain ⟨old,new⟩ := outside (dt := dt) hit
  refine ⟨legal,v,?_,val⟩
  exact (Allocation.cons_word (s := ⟨Stack.base,Stack.size,st⟩) (m := tail img pa dt)
    (x := v) new).mpr ((Allocation.cons_word (s := ⟨initStackPA,initStackSize,st⟩) old).mp word)

theorem entered (args : Reserved.known r ParseMemory.final = true)
    (init : e.regs = r.set 1 (read st 0x6c48 8)) :
    start.state e st m = Stack.frame r st m ∧ Match e st start.cells := by
  constructor
  · have eq := Reserved.update_eq _ _ args
    have shadow (v : Addr) : (r.set 1 (read st 0x6c48 8)).set 1 v = r.set 1 v := by
      funext j
      simp only [RegMap.set]
      split <;> rfl
    simp only [start,Model.state,ParseMemory.final,List.foldl_cons,List.foldl_nil,Regs.eval_set,
      Value.eval]
    have init' : Regs.init.eval e = r.set 1 (read st 0x6c48 8) := init
    rw [init',shadow]
    exact congrArg (fun regs => Stack.frame regs st m) eq
  intro c hc
  have eq : c = ⟨0x6c48,8,.reg 1⟩ := List.mem_singleton.mp hc
  subst c
  change read st 0x6c48 8 = trunc 8 (e.regs 1)
  rw [trunc8,init]
  rfl

end Discover

end M0.Runtime.Reloc
