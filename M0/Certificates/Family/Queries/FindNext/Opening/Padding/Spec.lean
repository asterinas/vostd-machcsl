import M0.Certificates.Family.Queries.FindNext.Opening.Proof
import M0.Certificates.Family.Queries.FindNext.Success.Link

/-! The leading NOPs after the root name are consumed *before* the
property loop. Later NOPs have different semantics in this library. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
open SkipEnter (Position load move)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {s t : Model} {r : Regs} {d : Data} {dt : File}
  {mask : Mask} {a : SiteInfo} {j k limit stop len : Nat}

def enter := rv_pc% KA.nodeFind [280]
def probe := rv_pc% KA.nodeFind [288]
def advance := rv_pc% KA.nodeFind [299]
def done := rv_pc% KA.nodeFind [307]

inductive Pads (dt : File) (mask : Mask) : Nat → Nat → Prop where
  | nil {j : Nat} : Pads dt mask j j
  | more {j k : Nat} (tag : Word dt mask j 4) (rest : Pads dt mask (j+4) k) :
      Pads dt mask j k

omit [Stack.Window] in
theorem Pads.bound (pads : Pads dt mask j stop) : j ≤ stop := by
  induction pads with
  | nil => exact Nat.le_refl _
  | more _ _ ih => omega

structure Base (s : Model) (a : SiteInfo) (j limit : Nat) : Prop where
  stack : s.regs.get 2 = .lit (sp a)
  result : s.regs.get 8 = .lit a.out
  cursor : s.regs.get 9 = .lit a.cursor
  device : s.regs.get 18 = .lit KA.deviceTree
  path : s.regs.get 22 = .lit a.key.path
  width : s.regs.get 24 = .lit a.key.width
  remains : s.regs.get 26 = .lit (addr (limit-j))
  pos : Position s.cells a.cursor j (limit-j)

structure Scan (s : Model) (a : SiteInfo) (j limit : Nat) : Prop extends Base s a j limit where
  pointer : s.regs.get 19 = .ptr (addr (j+4))
  prev : s.regs.get 10 = .lit (addr (limit-j+4))
  later : s.regs.get 11 = .lit (addr (limit-j-4))
  nop : s.regs.get 12 = .lit 0x04000000
  threshold : s.regs.get 13 = .lit 7

/-- After `nodeFind[280]` the subtraction accounts for the current
four-byte word, the stream length and the bytes before the root. -/
structure Entry (s : Model) (a : SiteInfo) (j limit : Nat) (total before : PAddr) : Prop
    extends Base s a j limit where
  pointer : Slot s.cells (sp a+8) (.ptr (addr j))
  widthReg : s.regs.get 13 = .lit 4
  totalReg : s.regs.get 23 = .lit total
  beforeReg : s.regs.get 25 = .lit before
  size : total-4-before = addr (limit-j+4)

def fits (s : Model) (a : SiteInfo) (j limit : Nat) : Bool :=
  match s.regs.get 23, s.regs.get 25 with
  | .lit total, .lit before =>
    decide (s.regs.get 2 = .lit (sp a) ∧ s.regs.get 8 = .lit a.out ∧
      s.regs.get 9 = .lit a.cursor ∧ s.regs.get 18 = .lit KA.deviceTree ∧
      s.regs.get 22 = .lit a.key.path ∧ s.regs.get 24 = .lit a.key.width ∧
      s.regs.get 26 = .lit (addr (limit-j)) ∧
      legal (a.cursor+0) 8 Stack.localBank = true ∧ inStack (a.cursor+0) 8 = true ∧
        lookup (offset (a.cursor+0)) 8 s.cells = some (.ptr (addr j)) ∧
      legal (a.cursor+8) 8 Stack.localBank = true ∧ inStack (a.cursor+8) 8 = true ∧
        lookup (offset (a.cursor+8)) 8 s.cells = some (.lit (addr (limit-j))) ∧
      legal (sp a+8) 8 Stack.localBank = true ∧ inStack (sp a+8) 8 = true ∧
        lookup (offset (sp a+8)) 8 s.cells = some (.ptr (addr j)) ∧
      s.regs.get 13 = .lit 4 ∧ total-4-before = addr (limit-j+4))
  | _,_ => false

theorem entry (ok : fits s a j limit = true) : ∃ total before, Entry s a j limit total before := by
  unfold fits at ok
  split at ok <;> try contradiction
  rename_i total before u v
  obtain ⟨base,out,cur,dev,path,width,remains,pl,ps,ptr,ll,ls,left,hl,hs,head,w,n⟩ :=
    of_decide_eq_true ok
  exact ⟨_,_,⟨⟨base,out,cur,dev,path,width,remains,⟨⟨pl,ps,ptr⟩,⟨ll,ls,left⟩⟩⟩,
    ⟨hl,hs,head⟩,w,u,v,n⟩⟩

theorem Entry.extend {total before : PAddr} (pre : Entry s a j limit total before)
    (ext : Extends (Substitution.model r s) t) : Entry t a j limit total before :=
  ⟨⟨ext.get pre.stack,ext.get pre.result,ext.get pre.cursor,ext.get pre.device,
    ext.get pre.path,ext.get pre.width,ext.get pre.remains,ext.position pre.pos⟩,
    ext.word pre.pointer,ext.get pre.widthReg,ext.get pre.totalReg,ext.get pre.beforeReg,pre.size⟩

def Saved (s t : Model) (a : SiteInfo) :=
  SkipProperty.Safe s.cells t.cells (sp a) a.cursor (abi a (s.regs.get 19))

theorem Saved.trans {u : Model} (left : Saved s t a) (right : Saved t u a) : Saved s u a :=
  fun x v hi clear old => right x v hi clear (left x v hi clear old)

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.Padding
