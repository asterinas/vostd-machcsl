import M0.Certificates.Family.Queries.FindNext.Reservations.Proof

/-! Discharge the shared deep-stack bound at the two original iterator slots. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipReturn (Slot)
open Pattern (Arg Params Fact)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

local instance activeReserveLink : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k limit depth stop m n : Nat}
  {s u : Model} {t q : Cut} {a : SiteInfo} {p : Params} {xs ys : Cells}

theorem Path.trace {path : Path} {body fields first : Nat}
    (pads : RootFields.Padding.Pads dt mask body fields)
    (items : RootFields.Fields dt mask (Opening.limit dt) fields first)
    (left : Walk direct img dt mask (Opening.limit dt) first)
    (right : Walk aliases img dt mask (Opening.limit dt) first)
    (code : path.checked = true) (ok : path.accepts img dt mask p body = true) :
    ∃ n, @Family.Trace Stack.Window.deep mask (Discover.data img dt)
      (fun t => Reserve.empty t = true) (Reserve.start dt) n := by
  obtain ⟨n,u,hit,post⟩ := path.execute pads items left right code ok
  have low (x : Cell) (mem : x ∈ (Reserve.start dt).cells) :
      x.pos+x.width ≤ Stack.Window.deep.size := by
    change x ∈ [⟨0x9de8,8,.ptr (Reserve.off dt)⟩,⟨0x9df0,8,.lit (Reserve.left dt)⟩] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have : 0x9e40 ≤ Stack.Window.deep.size := by decide +kernel
    rcases mem with rfl | rfl <;> exact Nat.le_trans (by exact of_decide_eq_true (by kernel_rfl)) this
  exact ⟨n,@traceOf Stack.Window.deep mask _ n _ _ (fun t => Reserve.empty t = true)
    (toDeep deepWrites low hit) post⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
