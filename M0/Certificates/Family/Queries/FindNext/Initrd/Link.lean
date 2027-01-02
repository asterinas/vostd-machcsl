import M0.Certificates.Family.Queries.FindNext.Initrd.Proof

/-! Restore the original deep stack window at the certificate boundary. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open Success
set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

local instance activeLink : Stack.Window := .whole

/-- Return the same masked trace required by existing family certificates
and the ordinary reservation-to-normalization proof. -/
theorem Path.trace {img : Image} {dt : File} {mask : Mask} {body fields j : Nat}
    {s : Path} {p : Pattern.Params}
    (before : Origin site img dt mask (Opening.limit dt) body fields j)
    (code : s.checked = true) (ok : s.accepts img dt mask p body fields j = true) :
    ∃ n, @Family.Trace Stack.Window.deep mask (Reserve.initData img dt)
      (fun t => Reserve.noInitrd t = true) Reserve.initStart n := by
  obtain ⟨n,u,hit,post⟩ := execute before code ok
  have empty (x : Cell) (mem : x ∈ Reserve.initStart.cells) :
      x.pos+x.width ≤ Stack.Window.deep.size := by
    exact False.elim (List.not_mem_nil mem)
  exact ⟨n,@traceOf Stack.Window.deep mask _ n _ _ (fun t => Reserve.noInitrd t = true)
    (toDeep deepWrites empty hit) post⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Initrd
