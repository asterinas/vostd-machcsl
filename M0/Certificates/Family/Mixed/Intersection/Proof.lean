import M0.Certificates.Family.Mixed.Intersection.Spec

/-! Deferring word normalization on AND is extensionally equal to
the ordinary guarded interpreter, including failed instructions. -/
namespace M0.Runtime.Reloc.Feature.Mixed.Intersection
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

private theorem immediate_eq (d : Data) (pc npc : PAddr) (s : Model) (op : Act) :
    immediate d pc npc s op = Reloc.act d pc npc s op := by
  unfold immediate
  split
  · rename_i rd rs rt
    simp only [Reloc.act,Regs.core,Regs.simple,Regs.write]
    split <;> try rfl
    cases (s.regs.get rs).band (s.regs.get rt) <;>
      simp only [Option.bind_some,Option.bind_none,Value.force_eq] <;> rfl
  rfl

private theorem sites_eq (h : Mask) (d : Data) (pc : PAddr) (s : Model) (xs : List Site) :
    xs.foldlM (atSite h d) (pc,s) = Family.sites h d pc s xs := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldlM_cons,Family.sites]
    simp only [atSite,immediate_eq]
    split <;> try rfl
    cases op : Reloc.act d i.pc (i.row.npc i.pc) s i.act with
    | none => rfl
    | some q => exact ih q.1 q.2

theorem firstBlock_eq (h : Mask) (d : Data) (c : Cut) :
    firstBlock h d c = Family.advance h d c 1 := by
  simp only [firstBlock,Family.advance,Family.run,Family.step,sites_eq]
  cases program.lookup c.pc with
  | none => rfl
  | some b =>
    simp only [bind,Option.bind]
    cases b.sites with
    | none => rfl
    | some xs =>
      dsimp only
      cases Family.sites h d c.pc c.model xs <;> rfl

theorem contribution_eq (cpu incoming : Masks) : contribution cpu incoming = cpu.meet incoming := by
  unfold contribution
  split
  · subst cpu
    simp only [neutral,Masks.meet,BitVec.allOnes_and]
  rfl

theorem reorder (d : Data) (c : Cut) (m : Masks) (unchanged : Bool) :
    Path d (arrival c m unchanged) (masked c m) 0 := by
  apply Path.weaken (c := arrival c m unchanged) (t := masked c m) rfl rfl
  intro x hx
  simp only [masked,arrival,List.mem_append] at hx ⊢
  rcases hx with h | h
  · left; right
    split
    · exact h
    simp only [Masks.cells,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    grind
  have split : x ∈ c.cells.take 2 ++ c.cells.drop 2 := by simpa using h
  rcases List.mem_append.mp split with ht | hd
  · exact .inl (.inl ht)
  exact .inr hd

end M0.Runtime.Reloc.Feature.Mixed.Intersection
