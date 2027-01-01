import M0.Certificates.Family.Queries.Iterator.Restore
import M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Link

/-! At the inlined child iterator in extension initialization the live
caller values are all in preserved registers and stack cells. Replace
the other registers by variables when resuming at the real return PC. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

structure Site where
  top : Nat
  point : Nat
  ret : PAddr

def extension : Site := ⟨0x3c70,0x3d38,rv_pc% KA.extensionInit [142]⟩

def Site.stack (a : Site) := SkipReturn.lower (Stack.addr a.top)
def Site.cursor (a : Site) := Stack.addr a.point

/-- A call writes its scratch frame below `top` and one disjoint region. -/
structure Region where
  top : Nat
  point : Nat
  width : Nat

def Region.write (r : Region) (i : Nat) :=
  decide (i < r.top ∨ r.point ≤ i ∧ i < r.point+r.width)

def Region.data (r : Region) (img : Image) (dt : File) : Data :=
  {Feature.data img dt with writable := r.write}

def Site.region (a : Site) : Region := ⟨a.top+16,a.point,16⟩
abbrev Site.data (a : Site) := a.region.data

/-- The suspended continuation may use every callee-saved register and
the real link register. Other values can be arbitrary symbolic words. -/
def preserved (i : Reg) : Bool :=
  i == 1 || i == 2 || i == 8 || i == 9 || (18 ≤ i.toNat && i.toNat ≤ 27)

def plain : Value → Bool
  | .reg _ => false
  | _ => true

def Region.stable (r : Region) (x : Cell) : Bool :=
  plain x.value && r.top ≤ x.pos && (x.pos+x.width ≤ r.point || r.point+r.width ≤ x.pos)

def Region.target (r : Region) (c : Cut) (pc : PAddr) (words : Cells) : Cut :=
  let regs : Regs := fun i => if preserved i then c.model.regs i else .reg i
  Cut.freeze pc ⟨regs,words ++ c.cells.filter r.stable⟩

def Site.words (a : Site) (limit stop : Nat) : Cells :=
  [⟨a.point,8,.ptr (addr (stop+4))⟩,⟨a.point+8,8,.lit (addr (limit-stop-4))⟩]

def Site.target (a : Site) (c : Cut) (limit stop : Nat) : Cut :=
  a.region.target c (jumpPc a.ret) (a.words limit stop)

def Site.call (a : Site) (c : Cut) (limit j : Nat) : Prop :=
  c.pc = KA.skipNode ∧ c.model.regs.get 2 = .lit (a.stack+80) ∧
  c.model.regs.get 10 = .lit a.cursor ∧ c.model.regs.get 1 = .lit a.ret ∧
  c.model.regs.get 11 = .lit KA.deviceTree ∧ c.model.regs.get 3 = .reg 3 ∧
  Iterator.word c.cells (a.cursor+0) (.ptr (addr j)) ∧
  Iterator.word c.cells (a.cursor+8) (.lit (addr (limit-j))) ∧
  ∀ i : Reg, preserved i = true → plain (c.model.regs i) = true

def Site.space (a : Site) (depth : Nat) : Prop :=
  a.top % 8 = 0 ∧ a.point % 8 = 0 ∧ 80*(depth+1)+192 ≤ a.top ∧
  a.top+80 ≤ a.point ∧ a.point+16 ≤ Stack.size ∧ a.point+16 ≤ 0x3ee8 ∧
  offset (a.cursor+0) = a.point ∧ offset (a.cursor+8) = a.point+8

instance (a : Site) (c : Cut) (limit j : Nat) : Decidable (a.call c limit j) := by
  unfold Site.call Iterator.word
  infer_instance

instance (a : Site) (depth : Nat) : Decidable (a.space depth) := by
  unfold Site.space
  infer_instance

/-- This check reads only the cursor and the subtree. No output register,
clobber value or execution length is supplied for the call. -/
def Site.resume (a : Site) (dt : File) (c : Cut) : Option Cut := do
  let some (.ptr pos) := Reloc.lookup a.point 8 c.cells | none
  let limit := Iterator.limit dt
  let (stop,depth) ← Tree.decode dt (scanMask dt) limit pos.toNat true
  guard (dt.size < 2^64 ∧ limit ≤ dt.size ∧ limit < 2^63 ∧
    a.space depth ∧ a.call c limit pos.toNat)
  return a.target c limit stop

end M0.Runtime.Reloc.Family.Queries.SkipFeature
