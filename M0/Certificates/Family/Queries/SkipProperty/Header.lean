import M0.Certificates.Family.Queries.SkipProperty.Tag

/-! Reuse the generic decoder and cursor stores for the incoming parser frame. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipProperty
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Frame Writable storeStep saved)
open SkipReturn (Slot assign)
open SkipEnter (Position)
open SkipEnter.Properties (Input Live Protected resume Parse)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {cs xs ys zs : Cells} {sp cur a : PAddr} {r : Regs}
  {j k len stop limit : Nat} {key : Fdt.Name} {v : Value} {abi : ABI}

open M0.Runtime.Node.Property (Four)

omit [Stack.Window] in
theorem clearSet {rd : BitVec 5} (eq : r.get rd = v) (nz : rd ≠ 0#5 := by decide +kernel) :
    r.set rd v = r := by
  rw [Regs.get,ite_eq_right nz] at eq
  funext x
  simp only [Regs.set]
  split
  · subst x; exact eq.symm
  rfl

omit [Stack.Window] in
theorem num {i : Nat} (hi : i < 2^64) : (addr i).toNat = i := by
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]

private theorem writable (w : Writable d a 8) : Property.writable d a = true := by
  simp only [Property.writable,Bool.and_eq_true]
  exact ⟨⟨w.1,w.2.1⟩,w.2.2⟩

theorem decode (h : Tagged s sp cur abi j (limit-j)) (eq : s.cells = spill xs sp abi)
    (src : Source d dt) (area : Area d sp cur abi) (item : Record dt mask limit j stop key) :
    ∃ t, Family.run mask d Property.Header.pc s 3 = some (KA.strAtOffset,t) ∧
      AtString t sp abi dt j ∧ High s.regs t.regs ∧ t.cells = advanced xs sp cur abi stop limit := by
  have room := item.payload
  have fit := item.limitOk
  have small := src.small
  have jj := num (i:=j) (by omega)
  have ll := num (i:=limit-j) (by omega)
  let z : Property.Header := ⟨addr j,cur,addr (limit-j),KA.deviceTree,
    Four.bytes dt ((addr j).toNat+4), Four.bytes dt ((addr j).toNat+8)⟩
  have ok : z.Fits dt mask d := by
    simp only [Property.Header.Fits,z,jj,ll]
    refine ⟨by omega,small,?_,item.fields,writable area.base.pointer,writable area.base.length⟩
    unfold used size at room
    omega
  have same : z.seed s = s := by
    simp only [Property.Header.seed,z,clearSet h.ptr,clearSet h.cursor,clearSet h.tree,clearSet h.left]
  refine ⟨z.finish s,?_,?_⟩
  · obtain ⟨sz,nm,wr⟩ := Property.Header.valid ok src.text src.size rfl rfl
    have first := z.size_ok s mask d sz
    rw [same] at first
    rw [Family.run,first,Option.bind_some,Family.run,z.name_ok s mask d nm,Option.bind_some,
      Family.run,z.cursor_ok s mask d wr,Option.bind_some]
    rfl
  have result := Property.Header.decoded s ok rfl rfl
  simp only [Property.Header.Decoded,show z.pos.toNat = j from jj,show z.left.toNat = limit-j from ll,
    Nat.sub_sub] at result
  obtain ⟨width,payload,tree,name,cells⟩ := result
  refine ⟨⟨⟨?_,width,payload,?_⟩,?_,?_,tree,name⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  · exact h.out
  · exact h.bound
  · exact h.stack
  · kernel_rfl
  rw [cells,eq,item.endAt]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipProperty
