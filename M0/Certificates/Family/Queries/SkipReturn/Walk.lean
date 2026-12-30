import M0.Certificates.Family.Queries.SkipReturn.Decode

/-! The byte-level forest and the mathematical parse have the same
closing boundary. A successful high-level walk continues after this
END_NODE with precisely the enclosing stack, regardless of siblings. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open SkipTail Fdt
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {mask : Mask} {dt : File} {j stop depth fuel : Nat} {hdr : Header}
  {stack : List Node} {node : Node} {state : PartialTree} {tree : Tree}

private theorem tailWalk (h : Tail dt mask j stop .endNode) (room : stop+4 ≤ hdr.stop)
    (aligned : j % 4 = 0)
    (ok : Fdt.walk dt hdr j (node :: stack) state fuel = some tree) :
    (stop+4) % 4 = 0 ∧ ∃ nextTree left, left < fuel ∧
      Fdt.walk dt hdr (stop+4) stack nextTree left = some tree := by
  generalize eq : Next.endNode = kind at h
  induction h generalizing fuel with
  | @last j kind token =>
    subst kind
    cases fuel with
    | zero => cases ok
    | succ n =>
      have tag : word dt j = 2 := token.value
      have finish : (Fdt.close state node stack).bind
          (fun t => Fdt.walk dt hdr (j+4) stack t n) = some tree := by
        simpa [Fdt.walk,room,guard,tag] using ok
      obtain ⟨t,_,rest⟩ := Option.bind_eq_some_iff.mp finish
      exact ⟨by omega,t,n,by omega,rest⟩
  | @pad j stop kind token tail ih =>
    subst kind
    cases fuel with
    | zero => cases ok
    | succ n =>
      have le := tail.ends.1
      have enough : j+4 ≤ hdr.stop := by omega
      have cont : Fdt.walk dt hdr (j+4) (node :: stack) state n = some tree := by
        simpa [Fdt.walk,enough,guard,token.value] using ok
      obtain ⟨align,t,k,lt,rest⟩ := ih room (by omega) cont rfl
      exact ⟨align,t,k,by omega,rest⟩

private theorem itemsWalk {enabled : Bool} (items : SkipEnter.Properties.Items dt mask hdr.stop enabled j stop)
    (aligned : j % 4 = 0)
    (ok : Fdt.walk dt hdr j (node :: stack) state fuel = some tree) :
    stop % 4 = 0 ∧ ∃ child left, left ≤ fuel ∧
      Fdt.walk dt hdr stop (child :: stack) state left = some tree := by
  induction items generalizing node fuel with
  | done => exact ⟨aligned,node,fuel,Nat.le_refl _,ok⟩
  | @more j mid stop key _ item _ ih =>
    cases fuel with
    | zero => cases ok
    | succ n =>
      have endAt := item.endAt
      unfold SkipProperty.used SkipProperty.size at endAt
      have nextAt : align4 (j+12+word dt (j+4)) = mid := by
        unfold align4 at *
        omega
      rw [Fdt.walk,item.tag.value] at ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      rw [nextAt] at ok
      obtain ⟨a,child,k,le,rest⟩ := ih (by unfold align4 at endAt;omega) ok
      exact ⟨a,child,k,by omega,rest⟩

/-- Consume a node header and its properties with an arbitrary enclosing
stack. The same argument applies to a child in a forest and a direct
function call on a single node. -/
theorem enterWalk {enabled : Bool} {key : Fdt.Name} {atPos : Nat}
    (tag : Word dt mask j 1) (name : Label dt mask j hdr.stop key)
    (props : SkipEnter.Properties.Items dt mask hdr.stop enabled (body j key) atPos)
    (children : Forest dt mask hdr.stop atPos stop depth enabled)
    (aligned : j % 4 = 0)
    (ok : Fdt.walk dt hdr j stack state fuel = some tree) :
    atPos % 4 = 0 ∧ ∃ child left, left < fuel ∧
      Fdt.walk dt hdr atPos (child :: stack) state left = some tree := by
  have start : body j key = Fdt.align4 (j+5+key.length) := by
    unfold body Fdt.align4
    omega
  cases fuel with
  | zero => cases ok
  | succ n =>
    have enough : j+4 ≤ hdr.stop := by
      have := children.bounds
      have fields := props.bound
      unfold body at fields
      omega
    have unclosed : state.root.isNone = true := by
      apply Classical.byContradiction
      intro bad
      simp [Fdt.walk,guard,enough,tag.value,bad] at ok
      cases ok
    have enter : Fdt.walk dt hdr (body j key) (⟨key,[]⟩ :: stack) state n =
        some tree := by
      rw [start]
      simpa [Fdt.walk,guard,enough,tag.value,unclosed,name.cstr] using ok
    have a : body j key % 4 = 0 := by rw [start]; unfold Fdt.align4; omega
    obtain ⟨b,child,remaining,le,fields⟩ := itemsWalk props a enter
    exact ⟨b,child,remaining,by omega,fields⟩

theorem Forest.walk {enabled : Bool} (h : Forest dt mask hdr.stop j stop depth enabled)
    (aligned : j % 4 = 0)
    (ok : Fdt.walk dt hdr j (node :: stack) state fuel = some tree) :
    (stop+4) % 4 = 0 ∧ ∃ nextTree left, left < fuel ∧
      Fdt.walk dt hdr (stop+4) stack nextTree left = some tree := by
  induction h generalizing node stack state fuel with
  | done tail room => exact tailWalk tail room aligned ok
  | @node j atPos mid stop depth enabled key tag name props children siblings childIH siblingIH =>
    obtain ⟨b,child,remaining,le,fields⟩ := enterWalk tag name props children aligned ok
    obtain ⟨midAlign,t,k,lt,rest⟩ := childIH b fields
    obtain ⟨finAlign,u,m,less,path⟩ := siblingIH midAlign rest
    exact ⟨finAlign,u,m,by omega,path⟩

end M0.Runtime.Reloc.Family.Queries.SkipReturn
