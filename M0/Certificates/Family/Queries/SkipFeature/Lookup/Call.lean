import M0.Certificates.Family.Queries.SkipFeature.Lookup.Link

/-! Cpu::property from its real call site. The fixed-size entry and
return blocks surround one structural search over arbitrary properties. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {c t target : Cut} {img : Image} {dt : File} {n : Nat} {v : Value}

open private M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA.independent from M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Proof

structure Caller where
  cpu : PAddr
  dst : PAddr
  ret : PAddr

def caller (c : Cut) : Option Caller := do
  let .lit ret := c.model.regs.get 1 | none
  let .lit dst := c.model.regs.get 10 | none
  let .lit cpu := c.model.regs.get 11 | none
  return ⟨cpu,dst,ret⟩

/-- The CPU object supplies the structure cursor. The key is the actual
read-only byte slice passed by the caller. -/
def Caller.entry (p : Caller) (a : Args) (c : Cut) : Prop :=
  c.pc = KA.cpuProperty ∧ c.model.regs.get 1 = .lit p.ret ∧
    c.model.regs.get 10 = .lit p.dst ∧ c.model.regs.get 11 = .lit p.cpu ∧
    c.model.regs.get 12 = .lit a.key ∧ c.model.regs.get 13 = .lit a.width ∧
    Iterator.word c.cells (p.cpu+72) (.lit KA.deviceTree) ∧
    Iterator.word c.cells (p.cpu+80) (.ptr (addr a.pos)) ∧
    Iterator.word c.cells (p.cpu+88) (.lit (addr (a.limit-a.pos)))

def Caller.field (p : Caller) (a : Args) (dt : File) (t : Cut) : Option Nat → Prop
  | none => Iterator.word t.cells (p.dst+0) (.lit 0)
  | some j =>
    Iterator.word t.cells (p.dst+0) (.ptr (addr (SkipProperty.start dt j))) ∧
    Iterator.word t.cells (p.dst+8) (.lit a.width) ∧
    Iterator.word t.cells (p.dst+16) (.ptr (addr (j+12))) ∧
    Iterator.word t.cells (p.dst+24) (.lit (addr (SkipProperty.size dt j)))

def Caller.result (p : Caller) (ans : Answer) (dt : File) (c t : Cut) : Prop :=
  p.entry ans.input c ∧ t.pc = jumpPc p.ret ∧
    (∀ i : Reg, preserved i = true →
      plain (c.model.regs i) = true ∧ t.model.regs i = c.model.regs i) ∧
    p.field ans.input dt t ans.field

instance (p : Caller) (a : Args) (dt : File) (t : Cut) (q : Option Nat) :
    Decidable (p.field a dt t q) := by
  cases q <;> unfold Caller.field Iterator.word <;> infer_instance

instance (p : Caller) (a : Args) (c : Cut) : Decidable (p.entry a c) := by
  unfold Caller.entry Iterator.word
  infer_instance

instance (p : Caller) (ans : Answer) (dt : File) (c t : Cut) :
    Decidable (p.result ans dt c t) := by
  unfold Caller.result
  haveI : ∀ i : Reg, Decidable (preserved i = true →
      plain (c.model.regs i) = true ∧ t.model.regs i = c.model.regs i) := fun i => by infer_instance
  haveI : Decidable (∀ i : Reg, preserved i = true →
      plain (c.model.regs i) = true ∧ t.model.regs i = c.model.regs i) := by infer_instance
  infer_instance

open private M0.Runtime.Reloc.Family.Substitution.lookup from M0.Certificates.Family.Substitution
open private M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value from M0.Certificates.Family.Queries.SkipFeature.Registers

private theorem word {pos : PAddr} (σ : Regs) (ok : Iterator.word t.cells pos v) :
    Iterator.word (Substitution.cut σ t).cells pos (Substitution.value σ v) :=
  ⟨ok.1,ok.2.1,M0.Runtime.Reloc.Family.Substitution.lookup σ ok.2.2⟩

theorem Caller.actual {p : Caller} {ans : Answer} (σ : Regs) (ok : p.result ans dt c t) :
    p.result ans dt c (Substitution.cut σ t) := by
  obtain ⟨entry,ret,stable,field⟩ := ok
  refine ⟨entry,ret,?_,?_⟩
  · intro i held
    obtain ⟨fixed,eq⟩ := stable i held
    refine ⟨fixed,?_⟩
    rw [Substitution.cut,Cut.thaw,Substitution.model]
    change Substitution.value σ (t.model.regs i) = _
    rw [eq]
    exact M0.Runtime.Reloc.Family.Queries.SkipFeature.plain_value fixed σ
  cases eq : ans.field with
  | none =>
    rw [eq] at field
    exact word σ field
  | some j =>
    rw [eq] at field
    obtain ⟨key,width,pointer,size⟩ := field
    exact ⟨word σ key,word σ width,word σ pointer,word σ size⟩

/-- The prologue and either return arm occupy two blocks each in this
ELF. Only these fixed adapters use the guarded interpreter. -/
def adapters : Nat := 2

def invoke (img : Image) (dt : File) (c : Cut) : Option (Nat × Cut) := do
  let p ← caller c
  let u ← Family.advance (probeMask dt) (Feature.data img dt) c adapters
  let ans ← lookup img dt u
  let t ← Family.advance (probeMask dt) (Feature.data img dt) ans.target adapters
  if p.result ans dt c t then return (ans.fields,t)
  else none

/-- A successful proposal proves the linked call from entry to the
actual return address. Every substituted continuation retains the
callee saves and the exact key/payload words or the None tag. -/
theorem invoked (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (ok : invoke img dt c = some (n,target)) :
    (∃ p u ans, ans.fields = n ∧ ans.correct img dt u ∧
      ∀ σ, Caller.result p ans dt c (Substitution.cut σ target)) ∧
    ∃ m, Segment img dt c target m := by
  unfold invoke at ok
  obtain ⟨p,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,pre,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ans,query,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,post,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i checked
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  obtain ⟨correct,m,body⟩ := verified ro query
  refine ⟨⟨p,u,ans,rfl,correct,fun σ => Caller.actual σ checked⟩,adapters+(m+adapters),?_⟩
  intro other agree
  obtain ⟨σ,path,gp⟩ := body agree
  have compatible := agree.features img
  have first : Feature.Path (Feature.data img other) c u adapters :=
    Feature.Path.ofAdvance (compatible.advance_ok pre)
  have last : Feature.Path (Feature.data img other) ans.target t adapters :=
    Feature.Path.ofAdvance (compatible.advance_ok post)
  have fixed := M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA.independent img other σ
  exact ⟨σ,first.trans (path.trans (Substitution.path σ fixed last)),gp⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
