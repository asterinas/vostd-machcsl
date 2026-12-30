import M0.Certificates.Family.Queries.SkipReturn.Spec

/-! Save slots are preserved twice around padding and once without padding.
The two final cursor words can be loaded by the caller. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {a : PAddr} {v : Value} {c : Caller}

theorem Slot.load (h : Slot cs a v) : fetch d cs .ld (.lit a) = some v := by
  rw [fetch,ite_eq_left (show legal a Load.ld.width Stack.localBank = true from h.legalAt),
    ite_eq_left (show inStack a Load.ld.width = true from h.stack)]
  change (lookup (offset a) 8 cs).bind (extend .ld) = _
  rw [h.known]; rfl

omit [Stack.Window] in
private theorem filtered {pos : Nat} (x : Cell) (outside : x.disjoint ⟨pos,8,v⟩ = true)
    (old : lookup pos 8 cs = some v) :
    lookup pos 8 (cs.filter x.disjoint) = some v := by
  induction cs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨p,n,u⟩ := y
    rw [lookup] at old
    by_cases same : p = pos ∧ n = 8
    · obtain ⟨hp,hn⟩ := same
      subst p n
      rw [List.filter_cons,ite_eq_left (show x.disjoint ⟨pos,8,u⟩ = true from outside),lookup,
        ite_eq_left (And.intro rfl rfl)]
      simpa using old
    rw [ite_eq_right same] at old
    rw [List.filter_cons]
    split
    · rw [lookup,ite_eq_right same]; exact ih old
    exact ih old

theorem Slot.put (h : Slot cs a v) (x : Cell)
    (outside : x.disjoint ⟨offset a,8,v⟩ = true) :
    Slot (x.put cs) a v := by
  refine ⟨h.legalAt,h.stack,?_⟩
  rw [Cell.put,lookup,ite_eq_right]
  · exact filtered x outside h.known
  intro same
  simp only [Cell.disjoint,same.1,same.2,Bool.or_eq_true,decide_eq_true_eq] at outside
  omega

private theorem Slot.save (h : Slot cs a v) (ok : Clear sp cur a) :
    Slot (saved cs cur p n) a v :=
  (h.put ⟨offset (cur+0),8,.ptr p⟩ ok.2.1).put ⟨offset (cur+8),8,.lit n⟩ ok.2.2

private theorem Slot.write (h : Slot cs a v) (ok : Clear sp cur a) :
    Slot (written cs sp cur p n 2) a v :=
  (h.save (p := p) (n := n) ok).put ⟨offset (sp+8),4,.lit 2⟩ ok.1

theorem Saved.save (h : Saved cs sp c) (ok : Layout sp cur) :
    Saved (saved cs cur p n) sp c :=
  ⟨h.ra.save ok.ra,h.s0.save ok.s0,h.s1.save ok.s1,h.s2.save ok.s2,h.s3.save ok.s3⟩

theorem Saved.write (h : Saved cs sp c) (ok : Layout sp cur) :
    Saved (written cs sp cur p n 2) sp c :=
  ⟨h.ra.write ok.ra,h.s0.write ok.s0,h.s1.write ok.s1,h.s2.write ok.s2,h.s3.write ok.s3⟩

private theorem putSelf (h : Writable d a 8) :
    Slot ((Cell.mk (offset a) 8 v).put cs) a v :=
  ⟨h.1,h.2.1,by rw [Cell.put,lookup,ite_eq_left ⟨rfl,rfl⟩]⟩

theorem updated (frame : Frame d sp cur) (ok : Layout sp cur) :
    Slot (written cs sp cur p n 2) (cur+0) (.ptr p) ∧
    Slot (written cs sp cur p n 2) (cur+8) (.lit n) := by
  have first := ok.cursor
  have second := ok.tag
  constructor
  · apply Slot.put
    · apply Slot.put
      · exact putSelf frame.pointer
      simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
      omega
    simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
    omega
  apply Slot.put
  · exact putSelf frame.length
  simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
  omega

end M0.Runtime.Reloc.Family.Queries.SkipReturn
