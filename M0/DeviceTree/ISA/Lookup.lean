import M0.Code.Advance
import M0.Layout.FdtKeys
import M0.DeviceTree.ISA.Iteration
import M0.DeviceTree.Parser.Search
import M0.Runtime.Geometry.Bounds

/-! Run the caller and the CPU property search. The ABI facts at
return follow from the preceding lookup and the original frame. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

open M0.Runtime.Allocation.Processors

theorem files [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image} {m : Memory}
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pub : Node.PublishedFrom pa dt m img) :
    Files i img m := by
  refine ⟨(Node.bounds i ok).1,?_,mapped,pub,Node.Property.rootReader i ok mapped pub.descriptor⟩
  simp only [Input.tailOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Nat.lt_of_lt_of_le (show Stack.localBank.limit < Input.Tail.apPA.toNat by decide +kernel)
    (Nat.le_trans (Nat.le_add_right _ _) ok.2)

namespace Isa

def requestPC := rv_pc% KA.extensionInit [311]
def keyVA := FdtKeys.isa
def desc := off+0x138
def out := off+0x118
def localOff := off-192

def caller (r : RegMap) :=
  let u := (r.set 12 (PcRel.upper requestPC keyVA)).set 12 keyVA
  let u := ((u.set 10 (Stack.addr out)).set 11 (Stack.addr desc)).set 13 9
  (u.set 1 (PcRel.upper (rv_next% requestPC [5]) KA.cpuProperty)).set 1 headPC

theorem call {r : RegMap} (sp : r.get 2 = KernelInit.frameSP) (m : Memory) (bank : RamBank) :
    program.run bank requestPC ⟨r,m⟩ 1 = some (KA.cpuProperty,⟨caller r,m⟩) := by
  rw [← set_known _ _ _ sp]
  kernel_rfl

structure Ready (r : RegMap) (st : Bytes) (pa : PAddr) (dt : File) (j : Nat) : Prop where
  sp : r.get 2 = KernelInit.frameSP
  one : r.get 9 = 1
  names : r.get 22 = table
  four : r.get 27 = 4
  rv32 : slot st 0x50 = 0x32337672
  sep : slot st 0x58 = 0x5f0000005f
  limit : slot st 0x60 = 0xb20
  more : slot st 0xd0 ≠ 0
  active : read st (off+0x110) 1 = 0
  tree : read st (desc+72) 8 = KA.deviceTree
  cursor : Node.Property.Slice st (desc+80) pa dt j

def dataPos (dt : File) (pos : Nat) := Fdt.word dt 8 + (pos+12)

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {j pos : Nat}
  {r t : RegMap} {st u : Bytes}

theorem preserve (post : Lookup.Outside st u localOff out) (k n : Nat)
    (before : k+n ≤ 0x118) : read u (off+k) n = read st (off+k) n := by
  apply Allocation.read_ext
  intro x hx
  exact post _ (by change off ≤ _; omega) (.inl (by unfold out; omega))

theorem selected (h : Ready r st pa dt j) (reg : Node.Property.Returned (caller r) t)
    (post : Lookup.Outside st u localOff out)
    {key : Fdt.Name} (value : Node.Property.Parsed u out pa dt pos key)
    (nz : Node.Property.keyVA pa dt (Node.Property.keyOff dt pos) ≠ 0)
    (length : Node.Property.count dt pos = size) :
    Selected t u (location pa (dataPos dt pos)) := by
  have name := value.name
  have len := value.len
  rw [length] at len
  refine ⟨⟨reg.sp.trans h.sp,reg.s1.trans h.one,value.raw,len,
    (reg.saved 22 (by decide) (by decide)).trans h.names,
    (reg.saved 27 (by decide) (by decide)).trans h.four,
    (preserve post _ _ (by decide)).trans h.rv32,(preserve post _ _ (by decide)).trans h.sep,
    (preserve post _ _ (by decide)).trans h.limit⟩,?_,?_,(preserve post _ _ (by decide)).trans h.active⟩
  · exact fun z => nz (name.symm.trans z)
  exact fun z => h.more ((preserve post 0xd0 8 (by decide)).symm.trans z)

theorem query (f : Files i img m) (p : Allocation.Plan i.config allowHigh)
    (h : Ready r st pa dt j) {fuel : Nat}
    (ok : findKey img dt keyVA 9 j fuel = some pos)
    (length : Node.Property.count dt pos = size) :
    ∃ k t u, program.run i.config.ram requestPC (Stack.frame r st (Node.blob pa dt :: m)) k =
      some (headPC,Stack.frame t u (Node.blob pa dt :: m)) ∧
      Selected t u (location pa (dataPos dt pos)) ∧
      Node.Property.Returned (caller r) t ∧ Lookup.Outside st u localOff out := by
  obtain ⟨key,search,nz⟩ := f.search ok
  have loc : Lookup.Placement desc := by constructor <;> decide +kernel
  have layout : Lookup.Layout localOff out := by constructor <;> decide +kernel
  have sp : (caller r).get 2 = Stack.addr (localOff+192) := h.sp
  obtain ⟨k,t,u,lookup,regs,value,post⟩ := Lookup.runAt loc p f.reader layout h.tree h.cursor
    sp rfl rfl (by change headPC.toNat % 2 = 0; decide +kernel) search
  exact ⟨_,t,u,Replay.Program.chain (call h.sp _ _) lookup,
    selected h regs post value nz length,regs,post⟩

end Isa

end M0.Runtime.Reloc
