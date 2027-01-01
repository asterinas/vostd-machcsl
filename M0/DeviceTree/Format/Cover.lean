import M0.DeviceTree.Format.Access
import M0.DeviceTree.Format.Slice

/-! Structure bytes and name reads cannot intersect a property payload
in a checked document. The result applies to every covered mask,
including masks with overlapping holes or zero-length fields. -/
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

variable {doc : Document} {fill : Fill} {f : Field} {p : Hole} {t : Token}

def Origin (ts : List Token) (f : Field) : Prop :=
  ∃ pos key, (⟨pos,.property key f⟩ : Token) ∈ ts

def Within (p : Hole) (f : Field) : Prop :=
  f.off ≤ p.start ∧ p.start + p.size ≤ f.off + f.len

def Payload (ts : List Token) (p : Hole) : Prop :=
  ∃ f, Origin ts f ∧ Within p f

def Covered (ts : List Token) (mask : Mask) : Prop :=
  Payload ts mask.ram ∧ ∀ p ∈ mask.fields, Payload ts p

theorem Origin.tail (h : Origin xs f) (tok : Token) : Origin (tok::xs) f := by
  obtain ⟨i,key,mem⟩ := h
  exact ⟨i,key,List.mem_cons_of_mem _ mem⟩

theorem Origin.cases_head (h : Origin (t::xs) f) :
    (∃ key, t.symbol = .property key f) ∨ Origin xs f := by
  obtain ⟨i,key,mem⟩ := h
  rcases List.mem_cons.mp mem with eq | rest
  · subst t
    exact .inl ⟨key,rfl⟩
  exact .inr ⟨i,key,rest⟩

theorem Origin.whole (h : Origin ts f) : Payload ts ⟨f.off,f.len⟩ :=
  ⟨f,h,Nat.le_refl _,Nat.le_refl _⟩

/-- Contiguous structure bytes read at a token. For a property this
includes its two metadata words and excludes the declared value. The
NOP check includes the first byte of the following tag. -/
def lead : Symbol → Nat
  | .enter name => 5 + name.length
  | .property _ _ => 12
  | .nop => 5
  | .leave => 4

variable {sym : Symbol}

private theorem lead_size (first : read dt hdr j = some (.more sym k)) :
    j + lead sym ≤ k+1 := by
  have dec := (read_spec first).2.2
  cases dec <;> simp only [lead,align4] <;> omega

private theorem value_size (first : read dt hdr j = some (.more sym k))
    (eq : ∃ key, sym = .property key f) :
    j + 12 = f.off ∧ f.off + f.len ≤ k := by
  obtain ⟨key,rfl⟩ := eq
  cases (read_spec first).2.2 with
  | property =>
    refine ⟨rfl,?_⟩
    change j+12+word dt (j+4) ≤ align4 (j+12+word dt (j+4))
    unfold align4; omega

theorem TokenStream.value_bound (bytes : TokenStream dt hdr j ts) (src : Origin ts f) :
    j + 12 ≤ f.off ∧ f.off + f.len ≤ hdr.stop := by
  induction bytes with
  | last => obtain ⟨_,_,mem⟩ := src;cases mem
  | step first rest ih =>
    obtain ⟨le,stop,_⟩ := read_bound first
    rcases src.cases_head with head|later
    · obtain ⟨eq,finish⟩ := value_size first head
      omega
    have := ih later
    omega

theorem TokenStream.separate (bytes : TokenStream dt hdr j ts) (src : Origin ts f)
    (mem : t ∈ ts) : t.pos + lead t.symbol ≤ f.off ∨ f.off + f.len ≤ t.pos := by
  induction bytes with
  | last => cases mem
  | step first rest ih =>
    rcases src.cases_head with head|later
    · obtain ⟨eq,finish⟩ := value_size first head
      rcases List.mem_cons.mp mem with rfl|tail
      · obtain ⟨key,prop⟩ := head
        rw [prop]
        exact Or.inl (Nat.le_of_eq eq)
      exact Or.inr (Nat.le_trans finish (rest.lower tail))
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Or.inl (Nat.le_trans (lead_size first) (by have := rest.value_bound later; omega))
    exact ih later tail

theorem Valid.visible (v : Valid dt doc fill) (covered : Covered doc.tokens mask)
    (mem : t ∈ doc.tokens) : Format.visible dt mask t = true := by
  have safe (i n : Nat)
      (valid : (t.pos ≤ i ∧ i+n ≤ t.pos + lead t.symbol) ∨ word dt 12 ≤ i) :
      mask.outside i n := by
    have outside (p : Hole) (h : Payload doc.tokens p) : p.outside i n := by
      obtain ⟨f,src,inside⟩ := h
      have := v.bytes.value_bound src
      have := v.bytes.separate src mem
      have := (Limits.of_header v.head).ordered
      unfold Hole.outside
      unfold Within at inside
      omega
    exact ⟨outside _ covered.1,fun h hh => outside h (covered.2 h hh)⟩
  obtain ⟨pos,sym⟩ := t
  unfold Format.visible
  cases sym <;> simp only [Bool.and_eq_true,decide_eq_true_eq,and_true] <;>
    simp only [lead,SkipProperty.start] at safe ⊢ <;>
    repeat' first | exact safe _ _ (by omega) | apply And.intro

theorem Valid.all_visible (v : Valid dt doc fill) (covered : Covered doc.tokens mask) :
    doc.tokens.all (Format.visible dt mask) = true :=
  List.all_eq_true.mpr fun _ m => v.visible covered m

end M0.Runtime.Fdt.Format
