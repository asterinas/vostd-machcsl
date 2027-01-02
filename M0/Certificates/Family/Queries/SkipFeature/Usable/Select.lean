import M0.Certificates.Family.Queries.SkipFeature.Usable.Link

/-! The extension iterator checks each usable CPU for the list
encoding before falling back to riscv,isa. Preserve the selected
property payload for the existing scan. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open SkipTail (addr)
open Fdt.Format (Token Head)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

open Feature Feature.Mixed

inductive Source where
  | disabled
  | extensions (count : Nat)
  | isa (count isaCount : Nat)
  | missing (count isaCount : Nat)
  deriving DecidableEq

def select (dt : File) (node : Fdt.Node) : Source :=
  if (Fdt.usableHart dt node).isSome then
    let n := count node "riscv,isa-extensions"
    if (node.get "riscv,isa-extensions").isSome then .extensions n
    else
      let m := count node "riscv,isa"
      if (node.get "riscv,isa").isSome then .isa n m else .missing n m
  else .disabled

def Source.ops : Source → List Op
  | .disabled => [.blocks 3]
  | .extensions n => [.blocks 3,.query n,.blocks 1]
  | .isa n m | .missing n m => [.blocks 3,.query n,.blocks 2,.query m,.blocks 1]

def Source.exit : Source → PAddr
  | .disabled => Walk.start
  | .extensions _ => Scan.listEntry
  | .isa .. => Isa.entry
  | .missing .. => rv_pc% KA.extensionInit [329]

def Source.payload (node : Fdt.Node) : Source → Option (Nat × Fdt.Field)
  | .extensions _ => (node.get "riscv,isa-extensions").map (488,·)
  | .isa .. => (node.get "riscv,isa").map (296,·)
  | _ => none

def carries (t : Cut) : Option (Nat × Fdt.Field) → Prop
  | none => True
  | some (k,prop) =>
    let sp := (t.model.regs.get 2).literal.getD 0
    t.model.regs.get 2 = .lit sp ∧
      Iterator.word t.cells (sp+addr k) (.ptr (addr prop.off)) ∧
      Iterator.word t.cells (sp+addr (k+8)) (.lit (addr prop.len))

instance (t : Cut) (p : Option (Nat × Fdt.Field)) : Decidable (carries t p) := by
  cases p with
  | none => unfold carries; infer_instance
  | some pair => cases pair; unfold carries Iterator.word; infer_instance

structure Route where
  status : Profile
  source : Source
  deriving DecidableEq

def Route.ops (r : Route) := r.status.ops ++ r.source.ops

def dispatch (img : Image) (dt : File) (c : Cut) : Option (Route × Cut) := do
  let (a,node,p,u) ← invoke img dt c
  guard (a.ret = (rv_pc% KA.extensionInit [198]))
  let s := select dt node
  let t ← batch img dt u s.ops
  if t.pc = s.exit ∧ carries t (s.payload node) then return (⟨p,s⟩,t)
  else none

open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution

private theorem carry {t : Cut} {p : Option (Nat × Fdt.Field)}
    (r : Regs) (ok : carries t p) : carries (Substitution.cut r t) p := by
  cases p with
  | none => trivial
  | some pair =>
    obtain ⟨k,prop⟩ := pair
    let sp := (t.model.regs.get 2).literal.getD 0
    obtain ⟨held,ptr,len⟩ := ok
    have reg : (Substitution.cut r t).model.regs.get 2 = .lit sp := by
      rw [Substitution.cut,Cut.thaw]
      change (Substitution.regs r t.model.regs).get 2 = _
      rw [Substitution.get,held]
      rfl
    unfold carries
    rw [reg]
    change Value.lit sp = Value.lit sp ∧ _
    exact ⟨rfl,⟨ptr.1,ptr.2.1,M0.Runtime.Reloc.Family.Substitution.lookup r ptr.2.2⟩,
      ⟨len.1,len.2.1,M0.Runtime.Reloc.Family.Substitution.lookup r len.2.2⟩⟩

theorem dispatched {img : Image} {dt : File} {c t : Cut} {route : Route}
    (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (ok : dispatch img dt c = some (route,t)) :
    (∃ a : Call, ∃ node, a.entry dt c ∧ a.node dt = some node ∧ node.named "cpu" = true ∧
      route = ⟨profile dt node,select dt node⟩ ∧ t.pc = route.source.exit ∧
      ∀ r, carries (Substitution.cut r t) (route.source.payload node)) ∧
    ∃ n, Segment img dt c t n := by
  unfold dispatch at ok
  obtain ⟨⟨a,node,p,u⟩,entry,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,path,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i result
  cases ok
  obtain ⟨input,source,named,eq,_,left,_⟩ := verified ro entry
  obtain ⟨_,right⟩ := sequence_sound (step:=Op.next img dt) (Op.sound ro) path
  exact ⟨⟨a,node,input,source,named,by rw [eq],result.1,fun r => carry r result.2⟩,
    _,Segment.trans left right⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
