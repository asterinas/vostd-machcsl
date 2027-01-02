import M0.DeviceTree.Format.RootFields
import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Prefix

/-! Recover the pre-root scan and the empty root name from the checked
wire grammar. NOPs before BEGIN_NODE need no separate offset table. -/
namespace M0.Runtime.Fdt.Format.Library
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open FindNext.RootFields.Padding (Pads)
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

variable {dt : File} {doc : Document} {fill : Fill} {hdr : Header}
  {mask : Mask} {xs : List Token} {k : Nat} {rs : Resources}

def rootAt : List Token → Nat
  | ⟨_,.nop⟩ :: ts => rootAt ts
  | tok :: _ => tok.pos
  | [] => 0

structure RootPrefix (dt : File) (mask : Mask) (start pos body limit : Nat) : Prop where
  pads : Pads dt mask start pos
  tag : SkipTail.Word dt mask pos 1
  name : SkipReturn.Label dt mask pos limit []
  room : pos+12 ≤ limit
  afterName : body = pos+8

private theorem tokenRoom (stream : TokenStream dt hdr k xs) : k+4 ≤ hdr.stop := by
  cases stream with
  | last h | step h _ => exact (read_spec h).2.1

private theorem leading (lim : Limits dt hdr) (tree : Root xs)
    (bytes : TokenStream dt hdr k xs) (free : xs.all (visible dt mask) = true) :
    RootPrefix dt mask k (rootAt xs) (bodyAt hdr xs) hdr.stop := by
  induction tree generalizing k with
  | @start pos ts body =>
    cases bytes with
    | step raw rest =>
      obtain ⟨align,room,tag⟩ := read_spec raw
      cases tag with
      | enter beginAt nul _ =>
        have head := (Bool.and_eq_true_iff.mp free).1
        have after : align4 (pos+5+([] : Name).length) = pos+8 := by
          simp only [align4,List.length_nil]
          omega
        have bound := tokenRoom rest
        rw [after] at bound
        exact ⟨.nil,token_word lim room beginAt head,label nul (by simp) head,by exact bound,
          rest.position_eq.trans after⟩
  | nop _ ih =>
    cases bytes with
    | step raw rest =>
      obtain ⟨_,room,tag⟩ := read_spec raw
      cases tag with
      | nop beginAt =>
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp free
        obtain ⟨pads,word,name,bound,after⟩ := ih rest tail
        exact ⟨.more (token_word lim room beginAt head) pads,word,name,bound,after⟩

theorem rootPrefix (valid : Valid dt doc fill) (read : Runtime.discover dt = some rs) :
    RootPrefix dt (scanMask dt) (word dt 8) (rootAt doc.tokens) (bodyAt doc.hdr doc.tokens)
      (FindNext.Opening.limit dt) := by
  have lim := Limits.of_header valid.head
  rw [←lim.structureStart,show FindNext.Opening.limit dt = doc.hdr.stop from lim.structureEnd.symm]
  exact leading lim valid.syntaxOk valid.bytes (valid.all_visible (valid.covered read true))

end M0.Runtime.Fdt.Format.Library
