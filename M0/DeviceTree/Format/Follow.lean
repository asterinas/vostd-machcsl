import M0.DeviceTree.Format.Visits

/-! Recover the actual next-token inputs for the linked root test
from the result of the direct component query. -/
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

theorem TokenStream.afterPrefix {front : List Token}
    (bytes : TokenStream dt hdr j (front ++ xs)) :
    TokenStream dt hdr (position hdr xs) xs := by
  induction front generalizing j with
  | nil =>
    rw [List.nil_append] at bytes
    rw [bytes.position_eq]
    exact bytes
  | cons tok rest ih =>
    rw [List.cons_append] at bytes
    cases bytes with
    | step _ nextTokens => exact ih nextTokens

namespace Library

variable {target : Name} {v : Visit} {vs : List Visit} {g : Gap} {rs : Resources}

theorem Closing.words (close : Closing xs) (limits : Limits dt hdr)
    (bytes : TokenStream dt hdr j xs) (free : xs.all (visible dt mask) = true) :
    Tail dt mask j (hdr.stop-8) .endNode ∧ 8 ≤ hdr.stop := by
  induction close generalizing j with
  | @close pos =>
    cases bytes with
    | step first rest =>
      rw [List.all_cons,Bool.and_eq_true] at free
      obtain ⟨_,space,dec⟩ := read_spec first
      cases dec with
      | leave tag =>
        cases rest with
        | last done =>
          obtain ⟨_,_,ending⟩ := read_spec done
          cases ending with
          | last _ bound =>
            rw [show hdr.stop-8 = pos by omega]
            exact ⟨.last (token_word limits space tag free.1),by omega⟩
  | pad _ ih =>
    cases bytes with
    | step first rest =>
      rw [List.all_cons,Bool.and_eq_true] at free
      obtain ⟨_,space,dec⟩ := read_spec first
      cases dec with
      | nop tag =>
        obtain ⟨tail,bound⟩ := ih rest free.2
        exact ⟨.pad (token_word limits space tag free.1) tail,bound⟩

theorem After.missing (h : After doc target v .missing)
    (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs) :
    Tail dt (scanMask dt) (v.stop+4) (doc.hdr.stop-8) .endNode ∧ 8 ≤ doc.hdr.stop := by
  obtain ⟨xs,⟨front,eq⟩,pos,ending⟩ := h
  have bytes := valid.bytes
  have free := valid.scan_visible hit
  rw [eq,List.all_append,Bool.and_eq_true] at free
  rw [eq] at bytes
  rw [←pos]
  exact Closing.words ending (Limits.of_header valid.head) bytes.afterPrefix free.2

theorem Before.words (padded : Before g xs) (limits : Limits dt hdr)
    (bytes : TokenStream dt hdr j xs) (free : xs.all (visible dt mask) = true) :
    Word dt mask j 4 ∧ Tail dt mask (j+4) g.after .child ∧ g.after+4 ≤ hdr.stop := by
  induction padded generalizing j with
  | last =>
    cases bytes with
    | step first rest =>
      rw [List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at free
      obtain ⟨_,space,dec⟩ := read_spec first
      cases dec with
      | nop tag =>
        cases rest with
        | step child later =>
          obtain ⟨_,room,value⟩ := read_spec child
          cases value with
          | enter childTag _ _ =>
            exact ⟨token_word limits space tag free.1,
              .last (token_word limits room childTag free.2.1),room⟩
  | more _ ih =>
    cases bytes with
    | step first rest =>
      rw [List.all_cons,Bool.and_eq_true] at free
      obtain ⟨_,space,dec⟩ := read_spec first
      cases dec with
      | nop tag =>
        obtain ⟨head,tail,bound⟩ := ih rest free.2
        exact ⟨token_word limits space tag free.1,.pad head tail,bound⟩

theorem After.stopped (h : After doc target v (.stopped g))
    (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs) :
    Word dt (scanMask dt) (v.stop+4) 4 ∧
    Tail dt (scanMask dt) (v.stop+4+4) g.after .child ∧ g.after+4 ≤ doc.hdr.stop := by
  obtain ⟨xs,⟨front,eq⟩,pos,padded⟩ := h
  have bytes := valid.bytes
  have free := valid.scan_visible hit
  rw [eq,List.all_append,Bool.and_eq_true] at free
  rw [eq] at bytes
  rw [←pos]
  exact Before.words padded (Limits.of_header valid.head) bytes.afterPrefix free.2

theorem After.found (h : After doc target v (.found j))
    (valid : Valid dt doc fill) (hit : Runtime.discover dt = some rs) :
    v.stop+4 = j ∧ Word dt (scanMask dt) j 1 ∧ j+4 ≤ doc.hdr.stop ∧
      ∃ name, Label dt (scanMask dt) j doc.hdr.stop name ∧ matchesName target name = true := by
  obtain ⟨xs,⟨front,eq⟩,pos,found⟩ := h
  obtain ⟨name,tail,rfl,matched⟩ := found
  have mem : (⟨j,.enter name⟩ : Token) ∈ doc.tokens := by simp [eq]
  have chars := (valid.syntaxOk.locate mem).1
  have clear := valid.visible (valid.covered hit true) mem
  have bytes := valid.bytes
  rw [eq] at bytes
  cases bytes.afterPrefix with
  | step first more =>
    obtain ⟨_,room,dec⟩ := read_spec first
    cases dec with
    | enter tag raw pad =>
      exact ⟨pos.symm,token_word (Limits.of_header valid.head) room tag clear,room,
        name,label (hdr := doc.hdr) raw chars clear,matched⟩

end Library

end M0.Runtime.Fdt.Format
