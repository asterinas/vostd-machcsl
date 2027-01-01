import M0.DeviceTree.Format.Peak
import M0.Certificates.Family.Queries.SkipEnter.Function.Spec
import M0.DeviceTree.Parser.Bytes

/-! Convert bounded reads from the DTB wire profile to the exact
label and property premises of the linked skip_current_node proof. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

structure Limits (dt : File) (hdr : Header) : Prop where
  first : 40 ≤ hdr.start
  structureStart : hdr.start = word dt 8
  structureEnd : hdr.stop = word dt 8 + word dt 36
  ordered : hdr.stop ≤ word dt 12
  inside : hdr.stop ≤ dt.size
  base : hdr.strings = word dt 12
  last : hdr.stringsEnd = word dt 12 + word dt 32
  fit : word dt 12 + word dt 32 ≤ dt.size

theorem Limits.of_header (h : header dt = some hdr) : Limits dt hdr := by
  unfold header at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  simp only [guard] at ok
  split at ok
  · rename_i valid
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
    exact ⟨valid.1.1.1,rfl,rfl,valid.1.2,Nat.le_trans valid.1.2 (by omega),rfl,rfl,valid.2⟩
  cases ok

/-- Only bytes actually loaded by the proof must be outside the
relocation mask. Property bodies are intentionally unrestricted. -/
def visible (dt : File) (mask : Mask) (t : Token) : Bool :=
  decide (mask.outside t.pos 4) &&
  match t.symbol with
  | .enter name => decide (mask.outside (t.pos+4) (name.length+1))
  | .property key _ => decide (mask.outside (t.pos+4) 8 ∧
      mask.outside (SkipProperty.start dt t.pos) (key.length+1))
  -- The ELF decoder checks a whole padded run. Overlap the next
  -- tag by one byte to rule out an empty hole exactly at the join.
  | .nop => decide (mask.outside t.pos 5)
  | .leave => true

theorem token_word {sym : Symbol} (lim : Limits dt hdr)
    (room : j+4 ≤ hdr.stop) (tag : word dt j = n) (free : visible dt mask ⟨j,sym⟩ = true) :
    Word dt mask j n :=
  ⟨Nat.le_trans room lim.inside,tag,fun i =>
    Mask.sub (of_decide_eq_true (Bool.and_eq_true_iff.mp free).1) i.isLt⟩

private theorem cstr_bytes (h : cstr dt j n = some key) :
    key.length < n ∧ ∀ i, i < key.length → dt.byte (j + i) ∈ key := by
  induction n generalizing j key with
  | zero => cases h
  | succ n ih =>
    rw [cstr] at h
    dsimp only at h
    split at h
    · cases h;simp
    obtain ⟨name,raw,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨size,mem⟩ := ih raw
    rw [List.length_cons]
    refine ⟨by omega,?_⟩
    intro i hi
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i =>
      rw [show j + (i+1) = j + 1 + i by omega]
      exact List.mem_cons_of_mem _ (mem i (by omega))

theorem label (raw : cstr dt (j+4) (hdr.stop-(j+4)) = some key)
    (chars : ∀ c ∈ key, c < 128) (free : visible dt mask ⟨j,.enter key⟩ = true) :
    Label dt mask j hdr.stop key := by
  refine ⟨raw,?_,of_decide_eq_true (Bool.and_eq_true_iff.mp free).2⟩
  intro idx
  rw [Reloc.byteNat]
  exact chars _ ((cstr_bytes raw).2 _ idx.isLt)

theorem property {field : Field} (lim : Limits dt hdr)
    (readAt : read dt hdr j = some (.more (.property key field) k))
    (valid : propertyName key = true) (free : visible dt mask ⟨j,.property key field⟩ = true) :
    SkipProperty.Record dt mask hdr.stop j k key := by
  obtain ⟨al,room,dec⟩ := read_spec readAt
  cases dec with
  | property tag width fits raw pad =>
    have index := of_decide_eq_true (Bool.and_eq_true_iff.mp fits).2
    rw [lim.base,lim.last] at index raw
    have value : SkipProperty.index dt j < word dt 32 := by
      unfold SkipProperty.index
      omega
    have size : word dt 12 + word dt 32 - (word dt 12 + word dt (j+8)) =
        SkipProperty.budget dt j := by unfold SkipProperty.budget SkipProperty.index;omega
    rw [size] at raw
    have stop : align4 (j+12+word dt (j+4)) = j+SkipProperty.used dt j := by
      unfold SkipProperty.used SkipProperty.size align4
      omega
    have clear : mask.outside (j+4) 8 ∧ mask.outside (SkipProperty.start dt j) (key.length+1) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp free).2
    refine ⟨token_word lim room tag free,clear.1,lim.inside,by omega,stop,lim.fit,
      value,raw,(cstr_bytes raw).1,?_,clear.2⟩
    intro idx
    rw [Reloc.byteNat]
    exact property_ascii valid _ ((cstr_bytes raw).2 _ idx.isLt)

end M0.Runtime.Fdt.Format
