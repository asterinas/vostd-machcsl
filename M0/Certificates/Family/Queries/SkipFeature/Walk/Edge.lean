import M0.Certificates.Family.Mixed.ISA.Spec
import M0.Certificates.Family.Invariant
import M0.Certificates.Family.Queries.SkipFeature.Walk.Link

/-! Entry and back edges of the extension initializer. Check the real
incoming mask words, counter and outgoing cursor. No dynamic block
count is supplied by a caller. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Feature Feature.Mixed

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

inductive Edge where
  | enter
  | intersection
  | missing
  deriving DecidableEq

def edge (pc : PAddr) : Option Edge :=
  if pc == FindNext.Cpus.ISA.returned then some .enter
  else if pc == Isa.exitPC || pc == Scan.listExit then some .intersection
  else if pc == (rv_pc% KA.extensionInit [329]) then some .missing
  else none

def Edge.blocks : Edge → Nat
  | .enter | .missing => 3
  | .intersection => 2

private def literal (c : Cut) (p : PAddr) : Option PAddr := do
  let some (.lit x) := Reloc.lookup (offset p) 8 c.cells | none
  return x

def incoming (c : Cut) (sp : PAddr) : Option (Masks × PAddr) := do
  let low ← literal c (sp+104)
  let high ← literal c (sp+112)
  let count ← literal c (sp+120)
  return (⟨low,high⟩,count)

def contribution (c : Cut) (sp : PAddr) : Option Masks := do
  if c.pc = Isa.exitPC then
    return ⟨← literal c (sp+64),← literal c (sp+24)⟩
  else
    return ⟨← (c.model.regs.get 19).literal,← (c.model.regs.get 25).literal⟩

/-- The list arm already has the two words in registers. The string
arm reloads them from the completed scan's saved slots. -/
def Edge.expected (c : Cut) (sp : PAddr) : Edge → Option (Masks × PAddr)
  | .enter => some (.initial,0)
  | .missing => do
    let (before,count) ← incoming c sp
    return (before,count+1)
  | .intersection => do
    let (before,count) ← incoming c sp
    let cpu ← contribution c sp
    return (cpu.meet before,count+1)

def Edge.post (k : Edge) (dt : File) (c t : Cut) (a : Args) (ms : Masks) (count : PAddr) : Prop :=
  let sp := a.frame.sp
  edge c.pc = some k ∧ a.check dt t ∧ c.model.regs.get 2 = .lit sp ∧
    k.expected c sp = some (ms,count) ∧
    Iterator.word t.cells (sp+104) (.lit ms.low) ∧
    Iterator.word t.cells (sp+112) (.lit ms.high) ∧
    Iterator.word t.cells (sp+120) (.lit count) ∧
    (k = .intersection → Iterator.word t.cells (sp+128) (.lit ms.low) ∧
      Iterator.word t.cells (sp+136) (.lit ms.high))

instance (k : Edge) (dt : File) (c t : Cut) (a : Args) (ms : Masks) (count : PAddr) :
    Decidable (k.post dt c t a ms count) := by
  unfold Edge.post Iterator.word
  infer_instance

def Edge.run (img : Image) (dt : File) (c : Cut) (k : Edge) : Option Cut := do
  let t ← Family.advance (probeMask dt) (Feature.data img dt) c k.blocks
  let a ← args t
  let (ms,count) ← k.expected c a.frame.sp
  if k.post dt c t a ms count then some t else none

theorem Edge.verified {img : Image} {dt : File} {c t : Cut} {k : Edge}
    (ok : k.run img dt c = some t) :
    (∃ a ms count, k.post dt c t a ms count) ∧
    Family.advance (probeMask dt) (Feature.data img dt) c k.blocks = some t := by
  unfold run at ok
  obtain ⟨z,path,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨ms,count⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i postcondition
  cases ok
  exact ⟨⟨a,ms,count,postcondition⟩,path⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
