import M0.Certificates.Checks.ChildShape.Link
import M0.Certificates.Checks.LookupShape.Link

/-! A reusable traversal needs an instruction proof for each distinct
child implementation. A new file may rearrange, insert or omit children.
Each call must match one checked body and its own exact return contract. -/
namespace M0.Runtime.Reloc.Family.Traversal
open MachCSL Pattern

structure Body where
  shape : ChildShape
  code : shape.checked (Child.counting false) = true

def Body.of {x : ChildShape} (h : x.checked (Child.counting false) = true) : Body := ⟨x,h⟩

structure Profile where
  memory : LookupShape
  entry : LookupShape
  bodies : List Body
  memoryCode : memory.ramCode = true
  entryCode : entry.cpuCode = true

namespace Profile

def of {m e : LookupShape} (h : m.ramCode = true) (k : e.cpuCode = true)
    (bodies : List Body) : Profile := ⟨m,e,bodies,h,k⟩

/-- Recheck each slot where it actually appears. In particular the
first call returns to a different PC than the loop back edge. -/
def covers (bodies : List Body) (img : Image) (dt : File) : List Child.Item → Bool → Bool
  | [], _ => true
  | x :: xs, first =>
    bodies.any (fun b => b.shape.fits img dt (Child.counting first) x.step) &&
      covers bodies img dt xs false

theorem walk {bodies : List Body} {img : Image} {dt : File}
    {xs : List Child.Item} {first : Bool} (h : covers bodies img dt xs first = true) :
    Family.walk img dt xs first = true := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b,_,ok⟩ := List.any_eq_true.mp head
    exact Bool.and_eq_true_iff.mpr ⟨ChildShape.counting b.code ok,ih rest⟩

def accepts (p : Profile) (img : Image) (dt : File) (r : Child.Route) (n : Nat) :=
  p.memory.ram img dt &&
  p.entry.cpus img dt r.children.parent r.children.start r.lookupBlocks &&
  covers p.bodies img dt r.children.items true && metadata img dt r.children n

/-- The number of bodies is independent of the number of harts.
The ordinary metadata check still validates all CPU classifications. -/
def traversal (p : Profile) {img : Image} {dt : File} {r : Child.Route} {n : Nat}
    (h : p.accepts img dt r n = true) : Family.Traversal img dt n := by
  simp only [accepts,Bool.and_eq_true] at h
  exact ⟨p.memory.blocks,r,LookupShape.discover p.memoryCode h.1.1.1,
    LookupShape.enter p.entryCode h.1.1.2,walk h.1.2,h.2⟩

end Profile
end M0.Runtime.Reloc.Family.Traversal
