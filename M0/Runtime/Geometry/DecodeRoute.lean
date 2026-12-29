import M0.Runtime.Geometry.DecodeStart

/-! End-to-end execution from the parser's iterator to the reservation
query. The resulting region is related to the two big-endian quantities
in the input file, with no assumptions on padding or spare stack bytes. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.DecodeRoute
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def blocks (w : Fdt.Widths) :=
  (DecodeStart.path w).length + (Decode.blocks w + (DecodeStore.path w).length)

theorem wideBlocks : blocks .wide = 23 := by decide +kernel

structure Field (b : BootConfig) (dt : File) (j : Nat) : Prop where
  length : dt.size = b.dtbBytes
  valid : j+(Fdt.memoryWidths dt).length ≤ dt.size
  base : Fdt.be dt j (Fdt.memoryWidths dt).address.bytes = b.ram.base
  size : Fdt.be dt (j+(Fdt.memoryWidths dt).address.bytes) (Fdt.memoryWidths dt).size.bytes = b.ram.size

structure Source (b : BootConfig) (dt : File) (j : Nat) (s : State) : Prop where
  sep : View.separated s.mem
  space : View.available s.mem Buffers.deep
  regs : Reserved.known s.regs DecodeStart.initial = true
  gp : bootGP s.regs
  file : View.hasSpan s.mem (Decode.blob b.dtb dt)
  iterator : DecodeStart.Iterator (Fdt.memoryWidths dt) s.mem (Rust.linearVA b.dtb + BitVec.ofNat 64 j)
  count : Report.Word s.mem Search.gapPA 8 0

def Stable (a : PAddr) (n : Nat) := DecodeStart.Stable a n ∧ DecodeStore.Stable a n
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  regs : Reserved.known t.regs DecodeStore.final = true
  gp : bootGP t.regs
  row : ∃ ds, hasSpan t.mem (Geometry.Normalize.input ds) ∧ (ramFor b).atOffset ds 0
  count : Report.Word t.mem Search.gapPA 8 1
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

variable {b : BootConfig} {dt : File} {j : Nat} {s u v : State}

private theorem ready (p : Plan b allowHigh) (mapped : b.dtb.toNat + dt.size ≤ 2^39)
    (f : Field b dt j) (h : Source b dt j s)
    (d : DecodeStart.Done (Fdt.memoryWidths dt) s.mem (Rust.linearVA b.dtb + BitVec.ofNat 64 j) u) :
    Decode.Source (Fdt.memoryWidths dt) b dt j u := by
  have r := d.regs
  simp only [Reserved.known,DecodeStart.final,DecodeStart.initial,List.cons_append,List.nil_append,
    List.all_cons,List.all_nil,Bool.and_eq_true,checkWord_eq,bne_iff_ne,and_true] at r
  obtain ⟨⟨_,ra⟩,⟨_,arg⟩,_,_,⟨_,one⟩,_,⟨_,sp⟩,_,_,_,_,⟨_,iter⟩,_,_,two⟩ := r
  refine ⟨by unfold View.separated; rw [d.shape]; exact h.sep,f.length,mapped,?_,f.valid,
    ⟨sp,iter,two,one⟩,arg,ra,d.pair,d.size⟩
  apply Decode.byteSpan h.sep d.shape h.file (by omega)
  intro a w old lo _
  apply d.keep old
  have left : Decode.pos.toNat + 32 ≤ 0x80290000 := by decide +kernel
  have right : 0x80290000 < b.dtbStart := p.layout.gap
  rw [p.valid.dtb_toNat] at lo
  simp only [DecodeStart.Stable,DecodeStart.region,Interval.apart]
  omega

private theorem registers (h : Reserved.known u.regs (DecodeStart.final (Fdt.memoryWidths dt)) = true)
    (r : Decode.Tuple (Fdt.memoryWidths dt) dt j u v) : Reserved.known v.regs DecodeStore.initial = true := by
  simp only [Reserved.known,DecodeStart.final,DecodeStart.initial,DecodeStore.initial,
    List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_eq_true,
    checkWord_eq,bne_iff_ne,and_true] at h ⊢
  rw [r.some,r.keep 2 (by decide) (by decide),
    r.keep 8 (by decide) (by decide),
    r.keep 9 (by decide) (by decide),
    r.keep 18 (by decide) (by decide),
    r.keep 20 (by decide) (by decide),
    r.keep 21 (by decide) (by decide),
    r.keep 22 (by decide) (by decide),
    r.keep 23 (by decide) (by decide),
    r.keep 24 (by decide) (by decide),
    r.keep 25 (by decide) (by decide),
    r.keep 26 (by decide) (by decide),
    r.keep 27 (by decide) (by decide)]
  obtain ⟨_,_,a,b,c,d,e,f,g,i,k,l,m,n⟩ := h
  exact ⟨e,a,f,⟨by decide,rfl⟩,g,i,k,l,b,m,n,c,d⟩

theorem run (p : Plan b allowHigh) (mapped : b.dtb.toNat + dt.size ≤ 2^39)
    (f : Field b dt j) (h : Source b dt j s) :
    ∃ t, program.run b.ram DecodeStart.pc s (blocks (Fdt.memoryWidths dt)) = some (KA.reservations,t) ∧ Done b s.mem t := by
  obtain ⟨u,start,d⟩ := DecodeStart.run p h.sep h.space h.regs h.gp h.iterator
  obtain ⟨v,readPair,r⟩ := Decode.tuple p (ready p mapped f h d)
  have shape := (runShape readPair).trans d.shape
  have base : v.regs.get 19 = b.base := by
    rw [BootConfig.base,← f.base,← r.base,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have size : Decode.clean (Fdt.memoryWidths dt).size (v.regs.get 11) = b.bytes := by
    rw [BootConfig.bytes,← f.size,← r.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have gp : bootGP v.regs := (r.keep 3 (by decide) (by decide)).trans d.gp
  have src : DecodeStore.Source (Fdt.memoryWidths dt) b v :=
    ⟨by unfold View.separated; rw [shape]; exact h.sep,registers d.regs r,base,size,gp,
     by unfold View.available; rw [shape]; exact h.space,
     r.writes.keep (d.keep h.count (by decide +kernel)) (by decide +kernel),
     r.writes.keep d.addr (by decide +kernel),r.empty⟩
  obtain ⟨t,store,out⟩ := DecodeStore.run p src
  refine ⟨t,transfer start (transfer readPair store),out.regs,out.gp,out.row,out.count,
    out.shape.trans shape,?_⟩
  intro a n w old stable
  refine out.keep (r.writes.keep (d.keep old stable.1) ?_) stable.2
  have free := stable.1
  simp only [DecodeStart.Stable,DecodeStart.region,Interval.apart] at free
  unfold apart
  omega

end M0.Runtime.Geometry.DecodeRoute
