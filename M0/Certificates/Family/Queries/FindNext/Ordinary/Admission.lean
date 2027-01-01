import M0.Certificates.Family.Queries.FindNext.Ordinary.Parameters
import M0.Certificates.Family.Queries.FindNext.Ordinary.Reads

/-! The prologue is checked once for each query key. The decoder
supplies the opening word, original name and bounds at every visit. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree)
open SkipTail (addr)

set_option maxHeartbeats 2700000
set_option maxRecDepth 65536

variable [Stack.Window] {x : Template} {img : Image} {dt : File} {mask : Mask}
  {j limit stop depth : Nat} {key target : Fdt.Name}

def preflight (x : Template) (mask : Mask) (img : Image) (dt : File)
    (target : Fdt.Name) : Bool :=
  let d := machine x img dt true
  decide (x.frame.alignment = none ∧ x.frame.room = 8 ∧
    Early.read d.ro (roOffset Memchr.biasVA) 8 = Memchr.bias ∧
    Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask ∧
    queryName d x.frame = target) &&
    basic d x.frame mask && x.buckets.all (·.all (observed d))

theorem accepts_of_tree (pre : preflight x mask img dt target = true)
    (tree : Tree dt mask limit j stop depth key true) (size : limit ≤ dt.size)
    (file : dt.size < 2^32)
    (small : j ≤ 2^32-512) (left : limit-j-8 ≤ 2^32-512)
    (pos : 0 < key.length) (miss : Fdt.Format.Library.matchesName target key = false) :
    accepts x mask img dt j limit = true := by
  simp only [preflight,Bool.and_eq_true,decide_eq_true_eq] at pre
  obtain ⟨⟨⟨align,width,bias,ro,query⟩,bare⟩,reads⟩ := pre
  have tiny : dt.size < 2^64 := by omega
  have low : limit ≤ 2^32 := by omega
  obtain ⟨_,props,children⟩ := tree.contents
  have endAt : SkipReturn.body j key + 4 ≤ limit := by
    have := props.bound
    have := children.bounds
    omega
  have src : SkipTail.Source (machine x img dt true) dt := ⟨rfl,rfl,tiny⟩
  obtain ⟨params,bind,whereAt,ptr,remain⟩ := parameters (dt:=dt) align width small left
    (by unfold SkipReturn.body at endAt;omega)
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · rw [Template.applies,bind]
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ptr,remain⟩,?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,rfl⟩
    intro bucket mem
    refine List.all_eq_true.mpr ?_
    intro q has
    exact observed_sound src tree.tag whereAt
      (List.all_eq_true.mp (List.all_eq_true.mp reads bucket mem) q has)
  rw [checks,tree.name.cstr]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,bare⟩,?_⟩
  · exact decide_eq_true ⟨pos,.inr bias,endAt,size,tiny,low,ro,tree.name.span,tree.name.ascii⟩
  simp only [query,miss,Bool.not_false]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
