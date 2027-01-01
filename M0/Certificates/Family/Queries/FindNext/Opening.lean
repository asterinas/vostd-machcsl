import M0.Certificates.Family.Queries.FindNext.Chain

/-! Connect the initial root lookup to the first reconstructed sibling call. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j : Nat}
  {s : Model} {t : Cut}

/-- The first requested component starts at the argument reader's real
find_node entry. It needs a separate static path because there is no
enclosing recursive search yet. -/
structure Opening where
  start : Pattern.ISA.Snapshot
  blocks : Nat
  buckets : List (List Pattern.Probe)
  final : Pattern.ISA.Snapshot
  alignment : Nat
  room : Nat
  firstChild : Nat

namespace Opening

def piece (x : Opening) : Piece := ⟨x.start,x.final,x.buckets,none⟩
def checked (x : Opening) := x.piece.checked lowerStack x.blocks
def limit (dt : File) := Fdt.word dt 8 + Fdt.word dt 36
def first (x : Opening) (dt : File) := Fdt.word dt 8 + x.firstChild

/-- The cursor and string table can move independently. Keep 512 bytes
of constant descriptor displacement for the symbolic arithmetic. -/
def descriptorParams (dt : File) (j alignment room : Nat) :=
  Pattern.parameters dt (j-alignment) ((Fdt.word dt 12-512)/8*8)
    (limit dt-j-room) 0 0 0 0 0

def parameters (x : Opening) (_a : SiteInfo) (dt : File) : Option Pattern.Params :=
  descriptorParams dt (Fdt.word dt 8) x.alignment x.room

section
variable [Stack.Window]

private def reads (cs : Cells) (p : PAddr) (x : Value) :=
  legal p 8 Stack.localBank = true ∧ inStack p 8 = true ∧
    lookup (offset p) 8 cs = some x

private instance (cs : Cells) (p : PAddr) (x : Value) : Decidable (reads cs p x) := by
  unfold reads
  infer_instance

private def abi (a : SiteInfo) (s : Model) (j limit : Nat) : Prop :=
  s.regs.get 2 = .lit ((a.stack+80)+336) ∧ s.regs.get 8 = .lit a.out ∧
  s.regs.get 9 = .lit a.cursor ∧ s.regs.get 18 = .lit KA.deviceTree ∧
  s.regs.get 20 = .lit 4 ∧ s.regs.get 21 = .lit 0x01000000 ∧
  s.regs.get 22 = .lit a.key.path ∧ s.regs.get 24 = .lit a.key.width ∧
  reads s.cells (a.cursor+0) (.ptr (SkipTail.addr j)) ∧
  reads s.cells (a.cursor+8) (.lit (SkipTail.addr (limit-j)))

private instance (a : SiteInfo) (s : Model) (j limit : Nat) : Decidable (abi a s j limit) := by
  unfold abi
  infer_instance

private theorem ready {limit : Nat} {a : SiteInfo} (h : abi a s j limit) :
    Ready s a.stack a.cursor a.out a.key j limit := by
  obtain ⟨stack,out,cur,dev,cnt,child,path,width,⟨p,q,r⟩,⟨u,v,w⟩⟩ := h
  exact ⟨stack,out,cur,dev,cnt,child,path,width,⟨⟨p,q,r⟩,⟨u,v,w⟩⟩⟩

end

/-- Verify all observed loads against the actual image and tree, and
check only the live arguments of the first sibling test at the exit. -/
def accepts (x : Opening) (a : SiteInfo) (img : Image) (dt : File) (mask : Mask) : Bool :=
  match x.parameters a dt with
  | none => false
  | some p =>
    Pattern.ISA.same (Reloc.Args.start dt) (x.start.cut p) &&
      x.piece.accepts p mask (searchData img dt) &&
      decide (x.final.pc = FindTail.descend ∧ abi a (x.final.state.eval p) (x.first dt) (Opening.limit dt))

variable {a : SiteInfo} {x : Opening}

def boundary (x : Opening) (a : SiteInfo) (dt : File) : Cut :=
  match x.parameters a dt with
  | none => Reloc.Args.start dt
  | some p => x.final.cut p

theorem enter (code : x.checked = true) (ok : x.accepts a img dt mask = true) :
    let t := x.boundary a dt
    Family.advance mask (searchData img dt) (Reloc.Args.start dt) x.blocks = some t ∧
      t.pc = FindTail.descend ∧ Ready t.model a.stack a.cursor a.out a.key (x.first dt) (Opening.limit dt) := by
  unfold accepts at ok
  split at ok <;> try contradiction
  rename_i p params
  simp only [boundary,params]
  obtain ⟨both,post⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨initial,obs⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨endAt,call⟩ := of_decide_eq_true post
  have path := Piece.correct (s:=x.piece) (d:=searchData img dt) code obs
  refine ⟨?_,endAt,?_⟩
  · rw [Pattern.ISA.same_eq initial]
    exact path
  rw [Pattern.ISA.Snapshot.cut,Cut.thaw]
  exact ready call
end Opening

end M0.Runtime.Reloc.Family.Queries.FindNext
