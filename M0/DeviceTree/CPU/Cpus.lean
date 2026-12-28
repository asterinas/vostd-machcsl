import M0.DeviceTree.CPU.Count
import M0.Runtime.Allocation.Copied

/-! At the call to Fdt.cpus all stack contents may be arbitrary. The
search reads two further header words from the published descriptor,
in addition to the four words used by property lookup. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open Allocation Allocation.Processors Node.Cpus

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {r : RegMap}
  {st u : Bytes} {parent pos blocks : Nat}

namespace Enter

def extra (dt : File) (a : PAddr) : Load → Option Value
  | .lwu =>
    if a = KA.deviceTree + 24 then some (.lit ((BitVec.ofNat 32 (Fdt.word dt 8)).setWidth 64)) else
    if a = KA.deviceTree + 52 then some (.lit ((BitVec.ofNat 32 (Fdt.word dt 36)).setWidth 64)) else
    record dt a .lwu
  | op => record dt a op

def data (dt : File) (ro : Bytes) : Data :=
  ⟨Dtb.byte dt,dt.size,ro,fun k => k < 0x3db0,extra dt⟩

theorem descriptor {e : Env} {ro : Bytes} {b : BootConfig} (p : Plan b allowHigh)
    (base : e.base = Rust.linearVA pa) (reader : Node.Property.Reader b.ram m pa dt)
    (desc : Node.Descriptor (memory st m) pa dt) : Extra e (data dt ro) b.ram m := by
  intro s a op x hit
  have h := Node.Cpus.fields p (Node.Cpus.descriptor desc s)
  have prev := rawExtra (ro := ro) (allow := fun k => k < 0x3db0) base reader s a op x
  change extra dt a op = some x at hit
  cases op <;> try exact prev hit
  rw [extra] at hit
  split at hit
  · subst a
    cases hit
    exact ⟨h.start.1,_,h.start.2,rfl⟩
  split at hit
  · subst a
    cases hit
    exact ⟨h.len.1,_,h.len.2,rfl⟩
  exact prev hit

theorem access {e : Env} (f : Files i img m) (p : Plan i.config allowHigh)
    (base : e.base = Rust.linearVA pa)
    (desc : Node.Descriptor (memory st (Node.blob pa dt :: m)) pa dt) :
    Access e (data dt (roBytes img)) i.config.ram (Node.blob pa dt :: m) := by
  have pos : e.base = location pa 0 := by rw [location,base]; simp
  have full : Slice dt 0 dt.size (Dtb.byte dt) := ⟨by simp,fun _ _ => by simp⟩
  obtain ⟨rest,rfl⟩ := f.published
  exact Access.file i pos full f.inside f.above f.mapped _ (descriptor p base f.reader desc)

def initial : Model :=
  ⟨((((Regs.init.set 1 (.lit Buffer.startPC)).set 2 (.lit sp)).set 8 (.lit Buffer.src)).set
    10 (.lit (sp+8))).set 11 (.lit KA.deviceTree),[]⟩

theorem entered {e : Env} {b : BootConfig} (h : AtCpus b (Stack.frame e.regs st m)) :
    initial.state e st m = Stack.frame e.regs st m := by
  have ra : e.regs.get 1 = Buffer.startPC := h.link
  have ptr : e.regs.get 2 = sp := h.stack
  have src : e.regs.get 8 = Buffer.src := h.src
  have out : e.regs.get 10 = sp+8 := h.out
  have tree : e.regs.get 11 = KA.deviceTree := h.tree
  simp only [initial,Model.state,Regs.eval_set,Value.eval]
  change Stack.frame (((((e.regs.set 1 _).set 2 _).set 8 _).set 10 _).set 11 _) st m = _
  rw [set_known _ _ _ ra,set_known _ _ _ ptr,set_known _ _ _ src,set_known _ _ _ out,
    set_known _ _ _ tree]

def Answer (dt : File) (parent pos : Nat) (t : Model) : Prop :=
  t.regs.get 2 = .lit sp ∧ t.regs.get 3 = .reg 3 ∧ t.regs.get 8 = .lit Buffer.src ∧
  lookup 0x3d60 8 t.cells = some (Child.ptr dt pos) ∧
  lookup 0x3d68 8 t.cells = some (Child.len dt pos) ∧
  lookup 0x3d80 8 t.cells = some (.lit KA.deviceTree) ∧
  lookup 0x3d88 8 t.cells = some (Child.ptr dt parent) ∧
  lookup 0x3d90 8 t.cells = some (Child.len dt parent) ∧
  lookup 0x3da8 1 t.cells = some (.lit 0)

instance (dt : File) (parent pos : Nat) (t : Model) : Decidable (Answer dt parent pos t) := by
  unfold Answer
  infer_instance

def check (img : Image) (dt : File) (parent pos blocks : Nat) : Bool :=
  match run program (data dt (roBytes img)) KA.cpus initial blocks with
  | none => false
  | some (pc,t) => pc == Buffer.startPC && decide (Answer dt parent pos t)

end Enter

end M0.Runtime.Reloc
