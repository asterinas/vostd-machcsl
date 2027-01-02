import M0.Certificates.Family.Mixed.ISA.Spec
import M0.Certificates.Family.Queries.Segments.Reach
import M0.Certificates.Family.Queries.SkipFeature.Batch

/-! Direct ISA scans from live machine states. The riscv,isa arm
passes through NodeProperty::as_str. The riscv,isa-extensions arm
starts at the list parser and returns at a different instruction. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
open MachCSL M0.Early M0.Mapped Feature.Mixed

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

def returned := rv_pc% KA.extensionInit [323]

def read (img : Image) (src : File) (c : Cut) : Option Cut := do
  let t ← batch img src c [.blocks 1,.readText]
  if c.pc = Isa.entry ∧ t.pc = returned then some t else none

variable {img : Image} {src : File} {c t : Cut}

theorem consumed (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (ok : read img src c = some t) :
    c.pc = Isa.entry ∧ t.pc = returned ∧ ∃ n, Segment img src c t n := by
  unfold read at ok
  obtain ⟨q,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i h
  cases ok
  exact ⟨h.1,h.2,sequence_sound (Op.sound ro) run⟩

open private M0.Runtime.Reloc.Family.Queries.SkipFeature.byteRule
  from M0.Certificates.Family.Queries.SkipFeature.Batch

def start (img : Image) (src : File) (c : Cut) : Option Cut :=
  if c.pc = Scan.listEntry then some c else read img src c

def target (pc : PAddr) := if pc = Scan.listEntry then Scan.listExit else Isa.exitPC

def scan (img : Image) (src : File) (c : Cut) (fuel : Nat) : Option (Segments.Cost × Cut) := do
  let u ← start img src c
  Segments.reach (M0.Runtime.Reloc.Family.Queries.SkipFeature.byteRule img src)
    (target c.pc) fuel u.pc u.model

theorem verified {cost : Segments.Cost} {fuel : Nat}
    (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (hit : scan img src c fuel = some (cost,t)) :
    (c.pc = Scan.listEntry ∨ c.pc = Isa.entry) ∧ t.pc = target c.pc ∧
      ∃ n, Segment img src c t (n+cost.blocks) := by
  unfold scan at hit
  obtain ⟨u,initial,rest⟩ := Option.bind_eq_some_iff.mp hit
  have pre : (c.pc = Scan.listEntry ∨ c.pc = Isa.entry) ∧ ∃ n, Segment img src c u n := by
    unfold start at initial
    split at initial
    · rename_i list
      cases initial
      exact ⟨.inl list,_,Segment.refl _ _ _⟩
    obtain ⟨entry,_,head⟩ := consumed ro initial
    exact ⟨.inr entry,head⟩
  obtain ⟨entry,_,head⟩ := pre
  obtain ⟨out,last⟩ := Segments.reached _ rest
  have tail : Family.advance (probeMask src) (Feature.data img src) u cost.blocks = some t := by
    unfold Family.advance
    cases e : Family.run (probeMask src) (Feature.data img src) u.pc u.model cost.blocks with
    | none => rw [e] at last; contradiction
    | some p =>
      obtain ⟨pc,s⟩ := p
      rw [e] at last
      exact last
  exact ⟨entry,out,_,Segment.trans head (Segment.advance tail)⟩

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Direct
