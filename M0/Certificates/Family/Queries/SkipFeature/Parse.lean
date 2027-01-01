import M0.Certificates.Family.Queries.SkipFeature.Record
import M0.Certificates.Family.Queries.SkipFeature.Proof

/-! Restore the key and payload slices and the advanced iterator as
symbolic words. Keep the caller bytes between the cursor and result,
including extension flags narrower than an XLEN word. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Function (Result Tree)

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536


open SkipEnter (address writable Position)
open SkipEnter.Properties (Scratch Items)

variable {a : Reader} {img : Image} {src dt : File} {c t : Cut} {q : Model}
  {j limit stop len : Nat} {key : Fdt.Name}

private theorem Reader.storage (space : a.space) :
    Scratch (a.region.data img dt) a.top ∧
      SkipProperty.Area (a.region.data img dt) a.stack a.stack (a.abi c) := by
  obtain ⟨al,base,lo,apart,hi,_⟩ := space
  have below (i : Nat) (l : i < a.top+16) : (a.region.data img dt).writable i = true := by
    change decide (i < a.top+16 ∨ a.out ≤ i ∧ i < a.out+32) = true
    exact decide_eq_true (.inl l)
  have scratch : Scratch (a.region.data img dt) a.top :=
    ⟨al,lo,by omega,fun i _ h => below i (by omega)⟩
  have ptr : SkipTail.Writable (a.region.data img dt) (a.stack+0) 8 :=
    writable a.top 0 (by omega) (by omega) (fun i _ h => below i (by omega))
  have size : SkipTail.Writable (a.region.data img dt) (a.stack+8) 8 :=
    writable a.top 8 (by omega) (by omega) (fun i _ h => below i (by omega))
  refine ⟨scratch,scratch.area (out := a.out) (point := a.top)
    ⟨ptr,size,SkipEnter.narrow size⟩ rfl base (by omega) hi al (Nat.le_refl _) (by omega) (.inr apart) ?_⟩
  intro i l h
  change decide (i < a.top+16 ∨ a.out ≤ i ∧ i < a.out+32) = true
  exact decide_eq_true (.inr ⟨l,h⟩)

private theorem Reader.known (space : a.space)
    (pos : Position q.cells a.stack stop (limit-stop))
    (out : SkipProperty.Fields q.cells (a.abi c) dt j len) :
    ∀ x ∈ a.words dt limit j stop len, Reloc.lookup x.pos x.width q.cells = some x.value := by
  obtain ⟨al,base,lo,apart,hi,_⟩ := space
  have field {p k : Nat} {v : Value} (eq : (p+k)%8 = 0) (fits : p+k+8 ≤ Stack.size)
      (known : SkipReturn.Slot q.cells (Stack.addr p + addr k) v) :
      Reloc.lookup (p+k) 8 q.cells = some v := by
    rw [←address p k eq fits]
    exact known.known
  intro x hx
  simp only [Reader.words,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact field (p := a.top) (k := 0) (by omega) (by omega) pos.ptr
  · exact field (p := a.top) (k := 8) (by omega) (by omega) pos.left
  · exact field (p := a.out) (k := 0) (by omega) (by omega) out.name
  · exact field (p := a.out) (k := 8) (by omega) (by omega) out.width
  · exact field (p := a.out) (k := 16) (by omega) (by omega) out.value
  exact field (p := a.out) (k := 24) (by omega) (by omega) out.bytes

theorem Reader.read (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (small : src.size < 2^64) (space : a.space) (call : a.call c limit j)
    (item : SkipProperty.Record src (scanMask src) limit j stop key) :
    ∃ n, Segment img src c (a.target src c limit j stop key.length) n := by
  obtain ⟨pc,sp,ra,gp,dst,cur,tree,p,l,ground⟩ := call
  have args : SkipProperty.Call c.model a.stack a.stack (a.abi c) :=
    ⟨⟨sp,ra,rfl,rfl,rfl,rfl⟩,dst,cur,tree⟩
  obtain ⟨scratch,area⟩ := Reader.storage (img:=img) (dt:=src) (c:=c) space
  obtain ⟨n,t,path,out,pos,words,high,_⟩ := SkipProperty.parse (d:=a.region.data img src)
    ⟨rfl,rfl,small⟩ ro (a.region.descriptor img src) area scratch.buffer item args ⟨p.slot,l.slot⟩
  have kept : Kept c t :=
    ⟨out.ret.trans ra.symm,out.stack.trans sp.symm,out.s0,out.s1,out.s2,out.bound,high⟩
  have bound := space.2.2.2.2.2
  have apart := space.2.2.2.1
  refine ⟨n,?_⟩
  intro dt agree
  exact Region.transfer (words:=a.words src limit j stop key.length)
    path pc gp ⟨by change a.top+16 ≤ 0x3ee8; omega,bound⟩ kept ground rfl
      (Reader.known space pos words) agree

theorem Reader.resumed (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (ok : a.resume src c limit j = some t) : ∃ n, Segment img src c t n := by
  unfold Reader.resume at ok
  simp only [guard] at ok
  split at ok <;> try contradiction
  rename_i facts
  obtain ⟨small,size,tag,space,call⟩ := facts
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨stop,len⟩,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨key,item,rfl⟩ := Items.take_ok size tag hit
  cases eq
  exact Reader.read ro small space call item

theorem property_verified (ro : SkipReturn.MaskLiteral (Feature.data img src))
    (ok : property src c = some t) : ∃ n, Segment img src c t n := by
  unfold property at ok
  repeat' first | contradiction | (split at ok) | (dsimp only at ok)
  exact Reader.resumed ro ok

end M0.Runtime.Reloc.Family.Queries.SkipFeature
