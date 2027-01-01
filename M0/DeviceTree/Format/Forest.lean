import M0.DeviceTree.Format.Reader

/-! Translate an arbitrary grammatical body to the existing machine
invariant. The recognized boundary is the precise return position of
the linked parser. No secondary decoder or ancestor trace is needed. -/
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

private theorem unpad {p : Nat} (ok : firstGap (⟨p,.nop⟩ :: ts) = none) :
    Library.gap p ts = none ∧ firstGap ts = none := by
  rw [Library.firstGap] at ok
  split at ok
  · cases ok
  exact ⟨by assumption,ok⟩

private theorem terminal {pad : Nat} (body : Body s xs)
    (bytes : TokenStream dt hdr j (xs ++ suffix)) (free : xs.all (visible dt mask) = true)
    (ok : firstGap xs = none) (last : Library.gap pad xs = none) :
    ∃ stop, Fdt.unpad dt j ((hdr.stop-j)/4) = some (stop,2) ∧
      mask.outside j (stop+4-j) ∧ (word dt j = 2 ∨ word dt j = 4) ∧
      j ≤ stop ∧ stop+4 ≤ hdr.stop ∧ peak xs = 0 ∧ TokenStream dt hdr (stop+4) suffix := by
  induction body generalizing pad j with
  | @close _ j =>
    rw [List.singleton_append] at bytes
    cases bytes with
    | step first rest =>
      obtain ⟨_,room,dec⟩ := read_spec first
      cases dec with
      | leave tag =>
        rw [List.all_cons,Bool.and_eq_true] at free
        refine ⟨j,?_,?_,.inl tag,Nat.le_refl _,room,rfl,rest⟩
        · rw [show (hdr.stop-j)/4 = (hdr.stop-(j+4))/4 + 1 by omega]
          simp [Fdt.unpad,tag]
        rw [Nat.add_sub_cancel_left]
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp free.1).1
  | @nop _ j _ body ih =>
    rw [List.cons_append] at bytes
    cases bytes with
    | step first rest =>
      obtain ⟨_,room,dec⟩ := read_spec first
      cases dec with
      | nop tag =>
        rw [List.all_cons,Bool.and_eq_true] at free
        obtain ⟨gap,good⟩ := unpad ok
        obtain ⟨stop,tail,span,_,below,space,level,more⟩ := ih rest free.2 good gap
        have head : mask.outside j 5 := of_decide_eq_true (Bool.and_eq_true_iff.mp free.1).2
        refine ⟨stop,?_,Reader.overlap head span,.inr tag,by omega,space,level,more⟩
        rw [show (hdr.stop-j)/4 = (hdr.stop-(j+4))/4 + 1 by omega]
        simp [Fdt.unpad,tag,tail]
  | child | property => cases last

/-- Fields end at the first non-property. The sibling decoder then
returns the exact mathematical peak and closing offset. -/
def Segment (dt : File) (hdr : Header) (mask : Mask) (s : Scope) (j : Nat)
    (xs suffix : List Token) : Prop :=
  ∃ atPos stop, Reader.Fields dt mask hdr.stop j atPos ∧
    Reader.Children dt mask hdr.stop atPos stop (peak xs) ∧
    j ≤ atPos ∧ atPos ≤ stop ∧ stop+4 ≤ hdr.stop ∧
    (s.children ≠ [] → atPos = j) ∧ TokenStream dt hdr (stop+4) suffix

private theorem finish (body : Body s xs)
    (bytes : TokenStream dt hdr j (xs ++ suffix)) (free : xs.all (visible dt mask) = true)
    (ok : firstGap xs = none) (last : Library.gap 0 xs = none) :
    Segment dt hdr mask s j xs suffix := by
  obtain ⟨stop,tail,span,tag,le,space,height,more⟩ := terminal body bytes free ok last
  refine ⟨j,stop,Reader.fields_done (by omega),?_,Nat.le_refl _,le,space,fun _ => rfl,more⟩
  rw [height]
  exact Reader.children_done tag (by omega) tail span

/-- Structural induction supplies both property and recursive child
contracts, with enough fuel at every call site. -/
theorem Body.segment (body : Body s xs) (lim : Limits dt hdr)
    (bytes : TokenStream dt hdr j (xs ++ suffix)) (free : xs.all (visible dt mask) = true)
    (ok : firstGap xs = none) : Segment dt hdr mask s j xs suffix := by
  induction body generalizing j suffix with
  | close => exact finish .close bytes free ok rfl
  | nop body _ => exact finish (.nop body) bytes free ok rfl
  | property allowed body ih =>
    rw [List.cons_append] at bytes
    cases bytes with
    | step first rest =>
      rw [List.all_cons,Bool.and_eq_true] at free
      have valid := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1
      have item := Fdt.Format.property lim first valid.2 free.1
      have tag := of_decide_eq_true (Bool.and_eq_true_iff.mp free.1).1
      obtain ⟨atPos,stop,props,children,a,b,c,_,more⟩ := ih rest free.2 ok
      have := read_bound first
      refine ⟨atPos,stop,Reader.fields_more item tag props,children,by omega,b,c,?_,more⟩
      intro hasChildren
      exact False.elim (hasChildren (List.isEmpty_iff.mp valid.1))
  | @child scope pos name inner tail allowed body siblings childIH tailIH =>
    rw [List.cons_append,List.append_assoc] at bytes
    cases bytes with
    | step first rest =>
      rw [List.all_cons,List.all_append,Bool.and_eq_true,Bool.and_eq_true] at free
      obtain ⟨a,b⟩ := Library.noGap_child body ok
      obtain ⟨al,room,dec⟩ := read_spec first
      cases dec with
      | enter tag raw pad =>
        have clear := of_decide_eq_true (Bool.and_eq_true_iff.mp free.1).1
        have chars := node_ascii (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
        have nameOk := label (hdr := hdr) raw chars free.1
        rw [show align4 (pos+5+name.length) = SkipReturn.body pos name by
          unfold SkipReturn.body align4; omega] at rest
        obtain ⟨atPos,mid,props,child,lo,le,fits,_,later⟩ := childIH rest free.2.1 a
        obtain ⟨start,stop,_,other,_,high,size,bound,after⟩ := tailIH later free.2.2 b
        have eq := bound (by simp [Scope.addChild])
        subst start
        have inside : pos+4 ≤ atPos := by unfold SkipReturn.body at lo;omega
        refine ⟨pos,stop,Reader.fields_done (by omega),?_,Nat.le_refl _,by omega,
          size,fun _ => rfl,after⟩
        rw [body.peak_child]
        exact Reader.children_more tag clear nameOk props child other inside le fits

end M0.Runtime.Fdt.Format
