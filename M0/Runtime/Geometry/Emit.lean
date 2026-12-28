import M0.Runtime.Geometry.Emit.Proof

/-! Link one normalizer search result to the generic table writer. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

def Pass.slot (p : Pass) : EmitSlot :=
  ⟨p.index,by cases p <;> decide,p.tag,p.index != 5⟩

def update (p : Pass) (l : RegionLayout) (xs : Bytes) :=
  deposit p.slot xs (word (p.begin l)) (word (p.finish l - p.begin l))

theorem updated (p : Pass) (l : RegionLayout) (xs : Bytes) :
    read (update p l xs) 0x3000 8 = word (p.index+1) := by
  exact appendRow_count p.slot.within xs _

theorem iteration {l : RegionLayout} (p : Pass) (v : l.Valid) (xs dst : Bytes) {s : Early.State}
    (hs : stage (work xs (data l dst)) (word p.index) (word (p.begin l)) (word l.ram.limit) s)
    (hn : read xs 0x3000 8 = word p.index) :
    ∃ t, Early.run cursor s (p.program ++ push) = some (after p.slot,t) ∧
      stage (work (update p l xs) (data l dst)) (word (p.index+1)) (word (p.finish l)) (word l.ram.limit) t ∧
      t.regs.get 28 = word p.index := by
  obtain ⟨u,run,pre⟩ := search p v xs dst hs
  refine chain run ?_
  have a := v.low
  have b := v.before
  have c := v.kernel
  have d := v.gap
  have e := v.blob
  have f := v.after
  have g := v.top
  have le : p.begin l < p.finish l ∧ p.finish l ≤ l.ram.limit := by
    cases p <;> simp only [Pass.begin, Pass.finish] <;> omega
  have last : bcond .BLTU (word (p.finish l)) (word l.ram.limit) = (p.index != 5) := by
    rw [bcond]
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt g,bne_iff_ne]
    cases p <;> simp only [Pass.index,Pass.finish] <;> omega
  have q := emitSlot p.slot xs (data l dst) (x := word (p.begin l)) (z := word (p.finish l))
    (h := word l.ram.limit) pre hn last
  have sub : word (p.finish l) - word (p.begin l) = word (p.finish l - p.begin l) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (Nat.le_of_lt le.1)
  rw [sub] at q
  exact q

end M0.Runtime.Geometry.Normalize
