import M0.DeviceTree.CPU.Cpus
import M0.Runtime.Reloc.Cut
import M0.Runtime.Reloc.Split
import M0.Runtime.Geometry.ParserInput
import M0.DeviceTree.Node.Published

/-! Relocatable checks from find_node("/chosen") through bootargs and
parse_initramfs_range. The witnesses record intermediate symbolic states.
They contain neither a concrete address of the DTB nor a boot hart. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Args
open M0.Rust.PostFdt

def extra (dt : File) (a : PAddr) : Load → Option Value
  | .lb => if a = Regions.fdtStatus then some (.lit 2) else none
  | op => Enter.extra dt a op

def writable (j : Nat) : Bool := j < 0xce70 || (0xfe80 ≤ j && j < 0xff28)

def data (img : Image) (dt : File) : Data :=
  ⟨Dtb.byte dt,dt.size,roBytes img,writable,extra dt⟩

def initial (dt : File) : Model :=
  let r := ((Regs.init.set 1 (.lit (rv_pc% KA.chosen [22]))).set 2 (.lit (KA.sp-0x31f0))).set 8 (.lit (KA.sp-0x110))
  let a := (r.set 10 (.lit (KA.sp-0x31e8))).set 11 (.lit (KA.sp-0x31b0))
  let b := ((a.set 12 (.lit Find.keyVA)).set 13 (.lit 7)).set 14 (.lit KA.deviceTree)
  let c := ((b.set 15 (.lit 0)).set 18 (.lit (KA.sp-0x180))).set 22 (.lit (KA.sp-0x110))
  ⟨c.set 9 (.lit Publish.flag),[⟨0xc000 + 0xe50,8,Child.ptr dt 0⟩,⟨0xc000 + 0xe58,8,Child.len dt 0⟩,
    ⟨0xc000 + 0xe60,8,.lit KA.earlyInfo⟩,⟨0xc000 + 0xe68,8,.lit Chosen.returnPC⟩]⟩

def start (dt : File) := Cut.freeze KA.nodeFind (initial dt)

/-- Only require the registers and stack cell consumed by ParseCall.
A present bootargs property leaves its length and string address in
s4 and s5. Neither value is fixed by the next contract. -/
def Final (c : Cut) : Prop :=
  c.pc = M0.Args.returnPC ∧
  c.model.regs.get 2 = .lit Publish.stack ∧ c.model.regs.get 3 = .reg 3 ∧
  c.model.regs.get 8 = .lit Copy.infoDst ∧ c.model.regs.get 9 = .lit Publish.flag ∧
  c.model.regs.get 18 = .lit (KA.sp-0x180) ∧ c.model.regs.get 19 = .reg 19 ∧
  c.model.regs.get 22 = .lit (KA.sp-0x110) ∧
  lookup (0xc000+0x3ef0) 8 c.cells = some (.lit 0)

instance (c : Cut) : Decidable (Final c) := by unfold Final; infer_instance

def Verified (img : Image) (dt : File) (n : Nat) :=
  ∃ c, @Cut.advance Stack.Window.whole (data img dt) (start dt) n = some c ∧ Final c

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    {i : Input machine dt pa fw} {img : Image} {m : Memory} {e : Env} {st : Bytes}

theorem access (f : Files i img m) (p : Allocation.Plan i.config allowHigh)
    (base : e.base = Rust.linearVA pa)
    (desc : Node.Descriptor (Node.Cpus.memory st (Node.blob pa dt :: m)) pa dt)
    (flag : ∀ t, Report.Word (Node.Cpus.memory t (Node.blob pa dt :: m)) oncePA 1 2) :
    Access e (data img dt) i.config.ram (Node.blob pa dt :: m) := by
  have pos : e.base = location pa 0 := by rw [location,base]; simp
  have full : Slice dt 0 dt.size (Dtb.byte dt) := ⟨by simp,fun _ _ => by simp⟩
  have old := Enter.descriptor (ro := roBytes img) p base f.reader desc
  obtain ⟨rest,rfl⟩ := f.published
  apply Access.file i pos full f.inside f.above f.mapped
  intro t a op x hit
  change extra dt a op = some x at hit
  cases op <;> try exact old t a _ x hit
  rw [extra] at hit
  split at hit
  · subst a
    cases hit
    exact ⟨p.legal Regions.fdtStatus 1,_,flag t,rfl⟩
  contradiction

def inputRegs (pa : PAddr) (dt : File) (f : RegFile) :=
  Find.regs pa dt (Input.atChosen pa dt f)

theorem regs (pa : PAddr) (dt : File) (f : RegFile) (eq : e.regs = inputRegs pa dt f) :
    (initial dt).regs.eval e = e.regs := by
  simp only [initial,Regs.eval_set,Value.eval,show Regs.init.eval e = e.regs by rfl,eq]
  rw [set_known _ 1 _ (by rfl),set_known _ 2 _ (by rfl),set_known _ 8 _ (by rfl),
    set_known _ 10 _ (by rfl),set_known _ 11 _ (by rfl),set_known _ 12 _ (by rfl),
    set_known _ 13 _ (by rfl),set_known _ 14 _ (by rfl),set_known _ 15 _ (by rfl),
    set_known _ 18 _ (by rfl),set_known _ 22 _ (by rfl),set_known _ 9 _ (by rfl)]

private theorem read_join (lo hi : Bytes) (j n : Nat) :
    read (Split.join lo hi) (0xc000+j) n = read hi j n := by
  change read (Split.join lo hi) (Input.Tail.deepSize+j) n = _
  rw [← Split.read_upper,Split.upper_join]

theorem stack (lo : Bytes) (img : Image) (f : RegFile) (base : e.base = Rust.linearVA pa) :
    Match e (Split.join lo (Find.stack img pa dt (Input.atChosen pa dt f))) (initial dt).cells := by
  let r := Input.atChosen pa dt f
  obtain ⟨ptr,len⟩ := Node.descriptor img pa dt r
  intro c hc
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> simp only [Cell.agrees,read_join,trunc8,Child.ptr,Child.len,Value.eval]
  · rw [ptr,Find.ptr,applyWord_eq,Find.base_eq,base,Nat.add_zero]
    simp [← Find.start_eq pa dt,Ascii.idx]
  · rw [len,Node.Property.available,Nat.sub_zero,← Find.length_eq pa dt]
    change _ = BitVec.ofNat 64 (Find.length pa dt).toNat
    simp
  · change read (write (write (write (write (stackBytes img) 0xe68 8 (r.get 1))
      0xe60 8 (r.get 8)) 0xe50 8 _) 0xe58 8 _) 0xe60 8 = _
    rw [Node.read_other _ _ _ _ (by decide),Node.read_other _ _ _ _ (by decide),Node.read_write]
    rfl
  change read (write (write (write (write (stackBytes img) 0xe68 8 (r.get 1))
    0xe60 8 (r.get 8)) 0xe50 8 _) 0xe58 8 _) 0xe68 8 = _
  rw [Node.read_other _ _ _ _ (by decide),Node.read_other _ _ _ _ (by decide),
    Node.read_other _ _ _ _ (by decide),Node.read_write]
  rfl

end Args

end M0.Runtime.Reloc
