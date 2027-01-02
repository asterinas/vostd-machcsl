import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Match

/-! The three cursor words and the outer spill set at the hand-off
to the post-root scan. Only offsets which can survive all writes in
the path parser are offered to the matched call. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536
local instance entryWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {r : Regs} {j : Nat}

private def keep (p : Nat) : Bool :=
  let a := Success.arguments
  decide (offset (sp a)+232 ≤ p ∧ (p < offset a.cursor ∨ offset a.cursor + 16 ≤ p))

def saved : Cells :=
  (anchor (Binary.File.pack ByteArray.empty)).cells.filter (fun c => keep c.pos)

private theorem filtered (p n : Nat) (cs : Cells) :
    lookup p n (cs.filter (fun c => keep c.pos)) = if keep p then lookup p n cs else none := by
  induction cs with
  | nil => simp [lookup]
  | cons c cs ih =>
    by_cases matchPos : c.pos = p
    · simp only [List.filter_cons,matchPos,lookup]
      cases flag : keep p <;> simp [flag,matchPos,lookup,ih]
    simp only [List.filter_cons]
    split <;> simp [matchPos,lookup,ih]

namespace Input
variable (x : Input)

def pos := (0 + addr x.j)+8

theorem entryRaw :
    let s := x.last
    let a := Success.arguments
    s.regs.get 2 = .lit (sp a) ∧ s.regs.get 8 = .lit a.out ∧
      s.regs.get 9 = .lit a.cursor ∧ s.regs.get 18 = .lit KA.deviceTree ∧
      s.regs.get 22 = .lit a.key.path ∧ s.regs.get 24 = .lit a.key.width ∧
      s.regs.get 26 = .lit x.body ∧ s.regs.get 13 = .lit 4 ∧
      s.regs.get 23 = .lit x.total ∧ s.regs.get 25 = .lit x.used ∧
      SkipReturn.Slot s.cells (a.cursor+0) (.ptr x.pos) ∧
      SkipReturn.Slot s.cells (a.cursor+8) (.lit x.body) ∧
      SkipReturn.Slot s.cells (sp a+8) (.ptr x.pos) ∧
      s.cells.filter (fun c => keep c.pos) = saved := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?spills⟩
  -- Separate the scratch cells from the static spills before comparison.
  -- The kernel checks both the split index and the entire suffix.
  case spills => exact Eq.trans (b:=x.last.cells.drop 42) (by kernel_rfl) (by kernel_rfl)
  all_goals kernel_rfl

variable {x}

private theorem pointerSize (h : x.Valid) : x.total-4-x.used = addr (x.limit-(x.j+8)+4) := by
  have eq : x.total-4-x.used-4 = addr (x.limit-(x.j+8)) := by
    rw [BitVec.sub_eq_add_neg (x.total-4-x.used) 4]
    exact h.body
  rw [←SkipTail.add4,←eq,BitVec.sub_add_cancel]

theorem Valid.entry (h : x.Valid) :
    Padding.Entry x.last Success.arguments (x.j+8) x.limit x.total x.used := by
  obtain ⟨a,b,c,d,e,f,g,w,total,n,ptr,left,save,_⟩ := x.entryRaw
  have pos : x.pos = addr (x.j+8) := by
    unfold Input.pos
    exact (congrArg (fun p : PAddr => p+8) (BitVec.zero_add (addr x.j))).trans (BitVec.ofNat_add x.j 8).symm
  refine ⟨⟨a,b,c,d,e,f,g.trans (congrArg Value.lit h.body),?_,?_⟩,?_,w,total,n,pointerSize h⟩
  · exact (congrArg (fun j => SkipReturn.Slot x.last.cells (Success.arguments.cursor+0) (.ptr j)) pos).mp ptr
  · exact (congrArg (fun j => SkipReturn.Slot x.last.cells (Success.arguments.cursor+8) (.lit j)) h.body).mp left
  · exact (congrArg (fun j => SkipReturn.Slot x.last.cells (sp Success.arguments+8) (.ptr j)) pos).mp save

theorem available {shelf : Success.Shelf} {p : Pattern.Params}
    (ok : Success.holds shelf Success.arguments p saved true = true) :
    Success.Available shelf Success.arguments p x.last.cells := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cells⟩ := x.entryRaw
  intro q mem
  obtain ⟨fixed,safe,valid,stack,hit⟩ := Success.Available.first ok q mem
  refine ⟨fixed,safe,valid,stack,?_⟩
  rw [←cells,filtered] at hit
  split at hit
  · exact hit
  cases hit

end Input

theorem openRoot {shelf : Success.Shelf} {p : Pattern.Params}
    (link : Linked img) (pads : Padding.Pads dt mask (Fdt.word dt 8) j)
    (tag : Word dt mask j 1) (name : SkipReturn.Label dt mask j (Opening.limit dt) [])
    (room : j+12 ≤ Opening.limit dt) (inside : Opening.limit dt ≤ dt.size)
    (small : dt.size < 2^32) (slots : Success.holds shelf Success.arguments p saved true = true) :
    ∃ n t total before,
      Family.advance mask (Reloc.Args.data img dt) (Reloc.Args.start dt) n = some t ∧
      t.pc = Padding.enter ∧
      Padding.Entry t.model Success.arguments (j+8) (Opening.limit dt) total before ∧
      Success.Available shelf Success.arguments p t.model.cells := by
  obtain ⟨n,r,leading,pre⟩ := reach link (dt:=dt) ⟨rfl,rfl,by omega⟩ pads (by omega) (by omega) tag
  let i : Input := ⟨img,dt,mask,r,j⟩
  have valid : i.Valid := ⟨pads.bound,room,inside,small,name⟩
  have call := Input.thenRun leading valid.matched
  have path : Family.advance mask (Reloc.Args.data img dt) (anchor dt) (n+40) =
      some (Cut.freeze Padding.enter i.last) := by
    rw [Family.advance,call,Option.map_some]
  refine ⟨_,_,i.total,i.used,maskCombine pre path,rfl,?_⟩
  rw [Cut.thaw]
  exact ⟨valid.entry,Input.available (x:=i) slots⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
