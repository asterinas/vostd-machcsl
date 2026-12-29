import M0.Certificates.Family.Queries.Cost
import M0.Certificates.Family.Checks

/-! Recover the ordinary masked execution of a memory lookup, CPU
lookup or iterator call from bounded pieces. The proposed lengths and
cursors can vary independently. The machine's return state must agree
with the proposed output and with the file decoder. -/
namespace M0.Runtime.Reloc.Family
open MachCSL M0.Early M0.Mapped Allocation Allocation.Processors Node.Cpus

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

section
variable [w : Stack.Window] {h : Mask} {d : Data} {post : Cut → Prop}
    {c : Cut} {n : Nat} {pc : PAddr} {state : Model}

theorem Trace.advance (ok : Trace h d post c n) :
    ∃ t, Family.advance h d c n = some t ∧ post t := by
  obtain ⟨xs,rfl,ok⟩ := ok
  induction xs generalizing c with
  | nil => exact ⟨c,ok⟩
  | cons x xs ih =>
    obtain ⟨left,tail⟩ := ok
    obtain ⟨t,rest,result⟩ := ih tail
    refine ⟨t,?_,result⟩
    rw [List.map_cons,List.sum_cons,Queries.advance_split,left,Option.bind_some]
    exact rest

theorem Trace.run (ok : Trace h d post (Cut.freeze pc state) n) :
    ∃ t, Family.run h d pc state n = some (t.pc,t.model) ∧ post t := by
  obtain ⟨t,step,done⟩ := ok.advance
  obtain ⟨⟨_,_⟩,exec,rfl⟩ := Option.map_eq_some_iff.mp step
  rw [Cut.thaw] at exec
  refine ⟨_,?_,done⟩
  rw [Cut.thaw]
  exact exec

end

variable {img : Image} {dt : File}

def memoryTrace (img : Image) (dt : File) (n : Nat) :=
  @Trace Stack.Window.deep (scanMask dt) (Discover.data img dt)
    (fun t => t.pc = Geometry.DecodeStart.pc ∧ Discover.Answer dt t.model)
    (Cut.freeze KA.fdtMemory Discover.start) n

def enterTrace (img : Image) (dt : File) (r : Child.Route) :=
  Trace (scanMask dt) (Enter.data dt (roBytes img))
    (fun t => t.pc = Buffer.startPC ∧
      Enter.Answer dt r.children.parent r.children.start t.model)
    (Cut.freeze KA.cpus Enter.initial) r.lookupBlocks

def childTrace (img : Image) (dt : File) (f : Child.Frame) (s : Child.Step) :=
  Trace (scanMask dt) (raw dt (roBytes img) (Child.writable f))
    (fun t => t.pc = f.ret ∧ Child.Answer f s dt t.model)
    (Cut.freeze KA.fdtChild (Child.start f s dt)) s.blocks

theorem memoryTrace.checked {n : Nat} (trace : memoryTrace img dt n) :
    discover img dt n = true := by
  obtain ⟨t,exec,pc,answer⟩ := Trace.run (w := Stack.Window.deep) trace
  unfold discover
  rw [exec]
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr pc,decide_eq_true answer⟩

theorem enterTrace.checked {r : Child.Route} (trace : enterTrace img dt r) :
    enter img dt r = true := by
  obtain ⟨t,exec,pc,answer⟩ := Trace.run trace
  unfold enter
  rw [exec]
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr pc,decide_eq_true answer⟩

theorem childTrace.checked {f : Child.Frame} {s : Child.Step} (trace : childTrace img dt f s) :
    child img dt f s = true := by
  obtain ⟨t,exec,pc,answer⟩ := Trace.run trace
  unfold child
  rw [exec]
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr pc,decide_eq_true answer⟩

/-- The same checked traversal can be combined with either independent
query runs or a shared proof for all status choices. -/
structure Traversal (img : Image) (dt : File) (n : Nat) where
  memoryBlocks : Nat
  route : Child.Route
  memory : discover img dt memoryBlocks = true
  cpus : enter img dt route = true
  children : walk img dt route.children.items true = true
  cpuFile : metadata img dt route.children n = true

def Traversal.certificate {n na nr ni ne : Nat} {masks : Feature.Masks} (t : Traversal img dt n)
    (args : @Trace Stack.Window.whole (scanMask dt) (Args.data img dt) Args.Final (Args.start dt) na)
    (tables : reservations img dt nr ni)
    (globals : Globals.imageOK img = true) (probe : FeatureProof img dt ne masks) :
    Certificate img dt n masks where
  args := na
  memoryBlocks := t.memoryBlocks
  reserved := nr
  initrd := ni
  features := ne
  route := t.route
  chosen := args
  ram := t.memory
  tables := tables
  globals := globals
  probe := probe
  cpus := t.cpus
  children := t.children
  cpuFile := t.cpuFile

end M0.Runtime.Reloc.Family
