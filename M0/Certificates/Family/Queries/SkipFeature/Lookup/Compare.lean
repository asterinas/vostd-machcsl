import M0.Certificates.Family.Queries.SkipFeature.Lookup.Parse

/-! A name of different length skips memcmp. For equal lengths the left
slice comes from the checked DTB strings block and the right slice from
the mapped ELF. The caller tests the sign-extended low word of the result. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

open SkipEnter (move)
open SkipEnter.Validate (branch)
open Allocation.Processors.Compare (narrowed)
open FindNext.Ordinary (alu sext)
open private M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.reads from M0.Certificates.Family.Queries.FindNext.Ordinary.Compare

private def answerPC := rv_pc% KA.cpuProperty [74]
private def callCode := rv_sites% KA.initSnapshot [comparePC,answerPC]
private def answerCode := rv_sites% KA.initSnapshot [answerPC,nextPC]

private def compared (f : Frame) (d : Data) (dt : File) (j : Nat) :=
  if narrowed (delta f d dt j) = 0 then somePC else nextPC

private theorem call (h : Live f s) (name : s.regs.get 19 = .ptr (addr (SkipProperty.start dt j))) :
    ∃ t, Family.step mask d comparePC s =
      some (KA.memcmp,ByteCompare.frame t (keyAt dt j) f.label f.width.toNat answerPC) ∧
      Live f t ∧ t.regs.get 19 = .ptr (addr (SkipProperty.start dt j)) ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let a := r.set 10 (.ptr (addr (SkipProperty.start dt j)))
    let b := a.set 11 (.lit f.path)
    let e := b.set 12 (.lit f.width)
    let g := (e.set 1 (.lit ((rv_pc% KA.cpuProperty [72])+0x4000))).set 1 (.lit answerPC)
    have frame : ByteCompare.frame ⟨g,cs⟩ (keyAt dt j) f.label f.width.toNat answerPC =
        ⟨g,cs⟩ := by
      have ret : g 1 = .lit answerPC := rfl
      have lhs : g 10 = (keyAt dt j).addr := rfl
      have rhs : g 11 = f.label.addr := by
        simp only [Frame.label,ByteCompare.Input.addr,ByteScan.Storage.address,BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
        rfl
      have count : g 12 = .lit (Ascii.idx f.width.toNat) := by
        simp only [Ascii.idx,BitVec.ofNat_toNat,BitVec.setWidth_eq]
        rfl
      simp only [ByteCompare.frame,ByteScan.preserve ret,ByteScan.preserve lhs,ByteScan.preserve rhs,
        ByteScan.preserve count]
    refine ⟨⟨g,cs⟩,?_,⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,name,rfl⟩
    rw [frame]
    change Family.sites mask d comparePC ⟨r,cs⟩ callCode = _
    unfold callCode
    rw [move (r:=r) 10 19 (.ptr (addr (SkipProperty.start dt j))) name,
      move (r:=a) 11 18 (.lit f.path) h.path,
      move (r:=b) 12 9 (.lit f.width) h.width]
    rfl

private theorem compare (h : Live f s) (name : s.regs.get 19 = .ptr (addr (SkipProperty.start dt j)))
    (src : Source d dt) (valid : f.valid mask)
    (record : SkipProperty.Record dt mask limit j stop key) (eq : addr key.length = f.width) :
    ∃ n t, Family.run mask d KA.memcmp
        (ByteCompare.frame s (keyAt dt j) f.label f.width.toNat answerPC) n = some (answerPC,t) ∧
      Live f t ∧ t.regs.get 19 = .ptr (addr (SkipProperty.start dt j)) ∧
      t.regs.get 10 = .lit (delta f d dt j) ∧ t.cells = s.cells := by
  obtain ⟨_,_,_,_,_,_,_,_,fit,validImage⟩ := valid
  have l : f.width.toNat ≤ key.length := by rw [←eq]; exact Nat.mod_le _ _
  have inside : SkipProperty.start dt j + key.length ≤ dt.size := by
    have a := record.strings
    have b := record.inside
    unfold SkipProperty.budget at b
    unfold SkipProperty.start
    omega
  have reads := M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.reads
    d (keyAt dt j) f.label f.width.toNat
  have run := ByteCompare.run (h:=mask) (d:=d) s (keyAt dt j) f.label answerPC
    (n:=f.width.toNat) f.width.isLt (src.size.symm ▸ src.small)
    (by change SkipProperty.start dt j + _ ≤ d.size; rw [src.size]; omega) fit
    (by
      intro i lo hi
      change SkipProperty.start dt j ≤ i at lo
      change i < SkipProperty.start dt j + _ at hi
      apply decide_eq_true
      have ok := Mask.sub record.span (j:=i-SkipProperty.start dt j) (by omega)
      rwa [Nat.add_sub_of_le lo] at ok)
    (by
      intro i lo hi
      change i < f.path.toNat + _ at hi
      exact ByteScan.Storage.permits validImage i lo (by omega))
  have go := ByteCompare.enter (pc:=KA.memcmp) (.inl rfl) run
  rw [show answerPC+0 = answerPC from BitVec.add_zero _,Ascii.jump_eq (by decide +kernel)] at go
  refine ⟨_,_,go,?_⟩
  unfold delta
  cases ByteCompare.search d (keyAt dt j) f.label f.width.toNat with
  | equal x =>
    simp only [ByteCompare.finish]
    split <;> exact ⟨⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,name,rfl,rfl⟩
  | different i x y =>
    exact ⟨⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,name,rfl,rfl⟩

private theorem answer (h : Live f s) (result : s.regs.get 10 = .lit (delta f d dt j))
    (name : s.regs.get 19 = .ptr (addr (SkipProperty.start dt j))) :
    ∃ t, Family.step mask d answerPC s = some (compared f d dt j,t) ∧
      Live f t ∧ t.regs.get 19 = .ptr (addr (SkipProperty.start dt j)) ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let v := narrowed (delta f d dt j)
    let a := r.set 10 (.lit v)
    refine ⟨⟨a,cs⟩,?_,⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,name,rfl⟩
    change Family.sites mask d answerPC ⟨r,cs⟩ answerCode = _
    unfold answerCode
    rw [alu (r:=r) 10 (.addiw 10 0) (.lit v) (sext (r:=r) result),
      branch (r:=a) .BEQ 10 0 42 v 0 somePC nextPC rfl rfl]
    simp only [bcond,beq_iff_eq,compared,v]

theorem choose (h : Input f s stop len) (field : Found f s dt j)
    (src : Source d dt) (valid : f.valid mask)
    (record : SkipProperty.Record dt mask limit j stop key) :
    ∃ n t, Family.run mask d (choosePC f key.length) s n =
        some (if matchesKey f d dt j key.length then somePC else nextPC,t) ∧
      Input f t stop len ∧ Found f t dt j := by
  unfold choosePC
  split
  · rename_i eq
    obtain ⟨a,enter,live,name,cs⟩ := call (d:=d) (mask:=mask) h.toLive field.name
    obtain ⟨n,b,body,done,ptr,result,cs'⟩ := compare live name src valid record eq
    obtain ⟨u,last,out,back,cs''⟩ := answer (mask:=mask) done result ptr
    have same := (cs''.trans cs').trans cs
    refine ⟨n+1+1,u,?_,⟨out,?_,?_⟩,⟨back,?_,?_⟩⟩
    · rw [Family.run,enter,Option.bind_some,run_split,body,Option.bind_some,Family.run,last]
      simp only [Option.bind_some,Family.run,matchesKey,eq,BEq.rfl,Bool.true_and,beq_iff_eq,compared]
    · rw [same]; exact h.saved
    · rw [same]; exact h.pos
    · rw [same]; exact field.value
    rw [same]; exact field.size
  rename_i mismatch
  refine ⟨0,s,?_,h,field⟩
  simp [Family.run,matchesKey,mismatch]

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
