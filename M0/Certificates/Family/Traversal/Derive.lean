import M0.Certificates.Family.Traversal.Profile
import M0.Certificates.Family.FromFile

/-! Build a traversal from the target bytes and a library of instruction
proofs. A tree can use a standard root, nonstandard children, or parts
from different sources. All choices are checked against the target. -/
namespace M0.Runtime.Reloc.Family.Traversal
open MachCSL Pattern

/-- Search code for RAM, /cpus and its children can be mixed freely.
An empty list retains the ordinary built-in search patterns. -/
structure Library where
  memories : List {x : LookupShape // x.ramCode = true} := []
  entries : List {x : LookupShape // x.cpuCode = true} := []
  bodies : List Body := []

namespace Library

private def ram (img : Image) (dt : File) :
    List {x : LookupShape // x.ramCode = true} → Option {n : Nat // Family.discover img dt n = true}
  | [] =>
    if ok : Discovery.fits img dt = true then
      some ⟨Discovery.count,Discovery.fits_ok ok⟩
    else none
  | p :: rest =>
    if ok : p.val.ram img dt = true then
      some ⟨p.val.blocks,LookupShape.discover p.property ok⟩
    else ram img dt rest

private def enter (img : Image) (dt : File) (parent pos : Nat) :
    List {x : LookupShape // x.cpuCode = true} → Option {n : Nat // ∀ xs, Family.enter img dt ⟨n,⟨parent,pos,xs⟩⟩ = true}
  | [] =>
    if ok : Search.fits img dt parent pos Search.count = true then
      some ⟨Search.count,fun _ => Search.fits_ok ok⟩
    else none
  | p :: rest =>
    if ok : p.val.cpus img dt parent pos p.val.blocks = true then
      some ⟨p.val.blocks,fun _ => LookupShape.enter p.property ok⟩
    else enter img dt parent pos rest

/-- Use the proposed span and block count together. A successful
observation supplies the actual return proof at this call site. -/
private def select (img : Image) (dt : File) (first : Bool) (seed : Child.Step) :
    List Body → Option {s : Child.Step // Family.child img dt (Child.counting first) s = true}
  | [] =>
    if ok : shared img dt first seed = true then some ⟨seed,shared_ok ok⟩ else none
  | b :: bs =>
    let s := b.shape.candidate seed
    if ok : b.shape.fits img dt (Child.counting first) s = true then
      some ⟨s,ChildShape.counting b.code ok⟩
    else select img dt first seed bs

private def assign (bs : List Body) (img : Image) (dt : File) :
    List Fdt.Node → Nat → (first : Bool) →
      Option {xs : List Child.Item // Family.walk img dt xs first = true}
  | [], _, _ => some ⟨[],rfl⟩
  | node :: nodes, pos, first => do
    -- Rebuild the next proposal at the checked cursor. A noncanonical
    -- sibling may have changed the size and position of every later one.
    let x ← (FromFile.children dt pos [node]).head?
    let ⟨s,ok⟩ ← select img dt first x.step bs
    guard (pos < s.stop)
    let ⟨xs,rest⟩ ← assign bs img dt nodes s.stop false
    return ⟨⟨s,x.kind⟩ :: xs,Bool.and_eq_true_iff.mpr ⟨ok,rest⟩⟩

def derive (p : Library) (img : Image) (dt : File) (n : Nat) :
    Option (Family.Traversal img dt n) := do
  let tree ← Fdt.parse dt
  let (parent,pos) ← Queries.cursors dt
  let ⟨nr,m⟩ ← ram img dt p.memories
  let ⟨ne,e⟩ ← enter img dt parent pos p.entries
  let ⟨xs,w⟩ ← assign p.bodies img dt tree.children pos true
  let q : Child.Schedule := ⟨parent,pos,xs⟩
  if valid : metadata img dt q n = true then return ⟨nr,⟨ne,q⟩,m,e xs,w,valid⟩
  none

end Library

def Profile.derive (p : Profile) :=
  Library.derive ⟨[⟨p.memory,p.memoryCode⟩],[⟨p.entry,p.entryCode⟩],p.bodies⟩

end M0.Runtime.Reloc.Family.Traversal
