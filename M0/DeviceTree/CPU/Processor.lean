import M0.DeviceTree.ISA.Lookup

/-! Combine the caller, FDT lookup, ASCII validation, instruction-set
scan, intersection and counter update for a single enabled CPU. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Isa

def matchesValue (dt : File) (pos : Nat) : Bool :=
  let j := dataPos dt pos
  Node.Property.count dt pos == size && j % 8 == 0 && j+size ≤ dt.size &&
    (List.range size).all fun k => Dtb.byte dt (j+k) == text k

def supports (img : Image) (dt : File) (j : Nat) : Bool :=
  (findKey img dt keyVA 9 j (Fdt.word dt 36 / 4)).any (matchesValue dt)

theorem bytes_ok {dt : File} {pos : Nat} (h : matchesValue dt pos = true) :
    Node.Property.count dt pos = size ∧ dataPos dt pos % 8 = 0 ∧
      Slice dt (dataPos dt pos) size text := by
  simp only [matchesValue,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

/-- Only the lookup result, the scratch areas and the five slots for
the masks and the counter can change in the caller's frame. -/
structure After (r t : RegMap) (st u : Bytes) : Prop where
  sp : t.get 2 = KernelInit.frameSP
  gp : t.get 3 = r.get 3
  tp : t.get 4 = r.get 4
  fp : t.get 8 = r.get 8
  one : t.get 9 = 1
  four : t.get 27 = 4
  low : slot u 0x68 = KernelInit.Isa.low &&& slot st 0x68
  high : slot u 0x70 = KernelInit.Isa.high &&& slot st 0x70
  seen : slot u 0x78 = slot st 0x78 + 1
  copyLow : slot u 0x80 = slot u 0x68
  copyHigh : slot u 0x88 = slot u 0x70
  kept : ∀ j, off ≤ j → writable j = false → (j < off+0x68 ∨ off+0x90 ≤ j) →
    (j < out ∨ out+32 ≤ j) → u j = st j

theorem after {r t v : RegMap} {st u w : Bytes} (regs : Node.Property.Returned (caller r) t)
    (post : Allocation.Processors.Lookup.Outside st u localOff out) (result : Updated t v u w) :
    After r v st w := by
  refine ⟨result.sp,result.gp.trans regs.gp,result.tp.trans regs.tp,result.fp.trans regs.s0,
    result.one,result.four,?_,?_,?_,result.copyLow,result.copyHigh,?_⟩
  · rw [result.low,slot,preserve post _ _ (by decide)]; rfl
  · rw [result.high,slot,preserve post _ _ (by decide)]; rfl
  · rw [result.seen,slot,preserve post _ _ (by decide)]; rfl
  intro j lo no gap away
  exact (result.outside j no gap).trans (post j lo away)

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} (i : Input machine dt pa fw)
    {img : Image} {m : Memory} {r : RegMap} {st : Bytes} {j : Nat}

theorem processor (layout : Geometry.Suitable i.config)
    (linked : Linked img) (fits : img.fits i.config = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (hn : Node.NoLeadingNop dt) (pub : Node.PublishedFrom pa dt m img)
    (image : roOK (roBytes img) = true) (check : supports img dt j = true)
    (h : Ready r st pa dt j) :
    ∃ k t u, program.run i.config.ram requestPC (Stack.frame r st (Node.blob pa dt :: m))
        (k+blocks) = some (nextPC,Stack.frame t u (Node.blob pa dt :: m)) ∧
      After r t st u := by
  have f := files i (i.geometryFits layout linked.tailLayout fits) mapped hn pub
  have p := Allocation.fromInput i (i.validLayout layout) (layout.room i.supported.valid)
  unfold supports at check
  cases eq : findKey img dt keyVA 9 j (Fdt.word dt 36 / 4) with
  | none => rw [eq] at check; cases check
  | some pos =>
    rw [eq] at check
    obtain ⟨len,aligned,slice⟩ := bytes_ok (pos := pos) (dt := dt) check
    obtain ⟨k,t,u,head,selected,regs,post⟩ := query f p h eq len
    obtain ⟨rest,rfl⟩ := pub
    obtain ⟨v,w,body,result⟩ := iteration i mapped f.inside f.above aligned slice image selected
      (⟨Rust.PostFdt.globalPA,56,Find.raw pa dt⟩ :: rest)
    exact ⟨k,v,w,Replay.Program.chain head body,after regs post result⟩

end Isa

end M0.Runtime.Reloc
