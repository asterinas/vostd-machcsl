import M0.Runtime.Reloc.Middle

/-! Turn preserved words and stable span boundaries into a partial
memory for Fdt::memory. Reads outside a span do not participate. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Discover
open Report Geometry View M0.Rust.PostFdt

theorem retain {m : Memory} {s : Span} {b : BootConfig} {t : State}
    (sep : View.separated m) (h : Parser.Ready b m t)
    (member : s ∈ m) (safe : Parser.Stable s.base s.len) :
    View.hasSpan t.mem s := by
  have hit : s.covers s.base s.len = true := by simp [Span.covers]
  have has : View.hasSpan m s := ⟨s,member,Subspan.refl _⟩
  have old : Word m s.base s.len (read s.bytes 0 s.len) := by
    rw [View.field sep has hit]
    simp [Span.read,Span.offset]
  have here : View.available t.mem ⟨s.base.toNat,s.len⟩ := by
    unfold View.available
    rw [h.shape]
    exact ⟨area s,List.mem_map_of_mem member,⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  obtain ⟨xs,visible⟩ := View.take here
  have same := h.keep old safe
  rw [View.field h.sep visible (by simp [Span.covers])] at same
  simp only [Span.read,Span.offset,Nat.sub_self] at same
  have eq : ∀ j < s.len, xs j = s.bytes j := by
    intro j hj
    have a := congrArg (fun x => nthByte (n := s.len) x j) same
    simpa only [nth_read _ _ _ _ hj,Nat.zero_add] using a
  obtain ⟨d,hd,sub,values⟩ := visible
  exact ⟨d,hd,sub,fun j hj => (eq j hj).symm.trans (values j hj)⟩

def tail (img : Image) (pa : PAddr) (dt : File) : Memory :=
  [Node.blob pa dt,⟨initRoPA,initRoSize,roBytes img⟩,⟨globalPA,56,Find.raw pa dt⟩]

local instance : Stack.Window := Stack.Window.deep

theorem separated (img : Image) {pa : PAddr} (dt : File) (st : Bytes)
    (above : globalPA.toNat + 56 ≤ pa.toNat) :
    View.separated (bytes st (tail img pa dt)) := by
  have ro : initRoPA.toNat + initRoSize ≤ globalPA.toNat := by decide +kernel
  have high : Stack.base.toNat + Stack.size ≤ initRoPA.toNat := by decide +kernel
  simp only [View.separated,bytes,tail,Node.blob,List.map_cons,List.map_nil,
    List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true,area,Interval.apart,false_implies]
  refine ⟨?_,?_,?_,fun _ => trivial⟩ <;> omega

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
  {i : Input machine dt pa fw} {t : State} {n : Nat}

theorem above (ok : i.tailOK img = true) : globalPA.toNat + 56 ≤ pa.toNat := by
  simp only [Input.tailOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Nat.le_trans (show globalPA.toNat + 56 ≤ Input.Tail.apPA.toNat by decide +kernel)
    (Nat.le_trans (Nat.le_add_right _ _) ok.2)

theorem initial (h : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (atMem : i.AtMemory img n t) :
    ∃ st, View.hasSpan t.mem ⟨Stack.base,Stack.size,st⟩ ∧
      View.simulation.holds (Stack.frame t.regs st (tail img pa dt)) t := by
  obtain ⟨u,ready⟩ := atMem.origin
  have sep := Args.sep i img h u
  have hi := above ok
  have safe : Parser.Stable pa dt.size := by
    have a : Return.top.toNat + 0x78 ≤ globalPA.toNat := by decide +kernel
    have b : (phys M0.Regions.source).toNat + 0x3000 ≤ globalPA.toNat := by decide +kernel
    have c : (phys M0.Regions.destination).toNat + 0x3000 ≤ globalPA.toNat := by decide +kernel
    have d : CollectEnd.saved.toNat + 0x3010 ≤ globalPA.toNat := by decide +kernel
    have lo : globalPA.toNat ≤ pa.toNat := Nat.le_trans (Nat.le_add_right _ _) hi
    exact ⟨⟨Or.inl (Nat.le_trans a lo),Or.inl (Nat.le_trans b lo),Or.inl (Nat.le_trans c lo)⟩,Or.inl (Nat.le_trans d lo)⟩
  have blob : View.hasSpan t.mem (Node.blob pa dt) :=
    retain sep ready (s := Node.blob pa dt) (List.mem_of_getElem? (i := 1) rfl) safe
  have ro := retain sep ready (s := ⟨initRoPA,initRoSize,roBytes img⟩)
    (List.mem_of_getElem? (i := 2) rfl) (by change Parser.Stable initRoPA initRoSize; decide +kernel)
  have desc := retain sep ready (s := ⟨globalPA,56,Find.raw pa dt⟩)
    (List.mem_of_getElem? (i := 3) rfl) (by change Parser.Stable globalPA 56; decide +kernel)
  obtain ⟨st,stack⟩ := View.take (base := Stack.base) (n := Stack.size) ready.frame.lo
  refine ⟨st,stack,rfl,View.relate (separated img dt st hi) ready.sep ?_⟩
  intro s member
  simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact stack
  · exact blob
  · exact ro
  exact desc

omit [Board] in
theorem liftSpan {m t : Memory} {s : Span} (rel : View.simulation.rel m t)
    (has : View.hasSpan m s) : View.hasSpan t s := by
  obtain ⟨_,_,inc,f,fm,ft⟩ := rel
  obtain ⟨d,hd,sub⟩ := has
  obtain ⟨v,hv,le⟩ := inc (area d) (List.mem_map_of_mem hd)
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  have inside := Interval.trans sub.1 le
  refine ⟨e,he,inside,?_⟩
  simp only [Interval.inside,area] at inside
  intro j hj
  rw [sub.fits (fm d hd) j hj,ft e he _ (by omega)]
  exact congrArg f (by omega)

end Discover

end M0.Runtime.Reloc
