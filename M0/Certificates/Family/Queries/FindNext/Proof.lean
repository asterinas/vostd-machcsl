import M0.Certificates.Family.Queries.FindNext.Transfer
import M0.Certificates.Family.Queries.FindNext.Guard

/-! Append the next rejected sibling search without materializing the skipped subtree. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable storeStep)
open SkipReturn (Slot assign)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t u v : Model} {xs ys zs : Cells} {sp cur out p pc pf npc a : PAddr} {r : Regs}
  {j k len stop limit n m : Nat} {key : Fdt.Name} {x y z : Value}

/-- A comparison only needs the descriptor, never the argument reader's
status byte. Keep the reservation caller's result range separate from
its contiguous scratch interval. -/
def comparison (img : Image) (dt : File) (reserve : Bool) : Data :=
  {searchData img dt with extra := if reserve then Enter.extra dt else Reloc.Args.extra dt}

def writes [w : Stack.Window] (high : Nat) (reserve : Bool) (i : Nat) : Bool :=
  if reserve && decide (0x9e40 ≤ w.size) then decide (i < high) || (decide (0x9d20 ≤ i) && decide (i < 0x9e40))
  else decide (i < high)

theorem writes.below {high i : Nat} {reserve : Bool} (lt : i < high) :
    writes high reserve i = true := by simp [writes,lt]

def limited (img : Image) (dt : File) (high : Nat) (reserve : Bool := false) : Data :=
  {comparison img dt reserve with writable := writes high reserve}

variable {high : Nat} {reserve : Bool} {origin : Cut} {target : Key} {entry : Cut} {img : Image}

theorem Rejected.ofCall {c : Cut}
    (hit : Family.advance mask (guarded d sp cur out) (Cut.freeze FindTail.descend (seed sp cur out target j limit)) n = some c)
    (pc : c.pc = KA.skipNode) (call : Called d c.model sp cur out target j limit)
    (saved : savedSlice c.model.cells sp = parentSlice Regs.init) :
    Rejected mask d sp cur out target j limit := by
  rw [Family.advance,Cut.thaw] at hit
  obtain ⟨⟨p,s⟩,path,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [Cut.thaw] at call saved
  change p = KA.skipNode at pc
  subst p
  exact ⟨n,s,path,call,saved⟩

/-- Extend a prefix of the real boot-argument search with the fresh
find_node invocation. This uses neither a previous child state nor a
concrete post-call model in the input. -/
theorem Ready.append (sep : Separate origin.cells)
    (pre : Family.advance mask (limited img dt high reserve) origin m = some entry)
    (pc : entry.pc = FindTail.descend) (h : Ready entry.model sp cur out target j limit)
    (rejected : Rejected mask (limited img dt high reserve) sp cur out target j limit) :
    ∃ n t, Family.advance mask (limited img dt high reserve) origin (m+n) = some t ∧
      t.pc = KA.skipNode ∧ Called (limited img dt high reserve) t.model sp cur out target j limit ∧
      Keeps entry.model.cells t.model.cells sp cur out ∧
      savedSlice t.model.cells sp = parentSlice entry.model.regs := by
  have independent : Independent (limited img dt high reserve) := by
    cases reserve
    · exact arguments_independent img dt
    exact discover_independent img dt
  obtain ⟨n,u,path,out,kept,saved⟩ := h.call (sep.advance pre) independent rejected
  refine ⟨n,Cut.freeze KA.skipNode u,maskCombine pre ?_,rfl,?_⟩
  · rw [Family.advance,pc,path,Option.map_some]
  rw [Cut.thaw]
  exact ⟨out,kept,saved⟩

/-- Between the returns of two sibling searches, the parent handles
the miss, restores its spill slots, recognizes the next token, and
compares the next name before invoking skip_current_node again. -/
theorem Called.sibling {done : Cut} {n : Nat} (sep : Separate origin.cells)
    (pre : Family.advance mask (limited img dt high reserve) origin n = some done)
    (pc : done.pc = jumpPc FindTail.miss)
    (h : Called (limited img dt high reserve) s sp cur out target j limit)
    (back : SkipEnter.Function.Result s done.model sp cur FindTail.miss limit stop)
    (small : dt.size < 2^64) (size : limit ≤ dt.size)
    (layout : SkipReturn.Layout sp cur)
    (room : stop+8 ≤ limit) (word : Word dt mask (stop+4) 1)
    (rejected : Rejected mask (limited img dt high reserve) sp cur out target (stop+4) limit) :
    ∃ k t, Family.advance mask (limited img dt high reserve) origin (n+5+k) = some t ∧
      t.pc = KA.skipNode ∧ Called (limited img dt high reserve) t.model sp cur out target (stop+4) limit ∧
      Keeps s.cells t.model.cells sp cur out ∧
      savedSlice t.model.cells sp = savedSlice s.cells sp := by
  obtain ⟨u,f,_,pos,par,wrote⟩ := h.pending.toContext.continueAt (dt:=dt)
    ⟨rfl,rfl,small⟩ layout back.out back.kept (by omega) (by omega) word
  let d := limited img dt high reserve
  change Family.run mask d (jumpPc FindTail.miss) done.model 5 = some (FindTail.descend,u) at f
  let q := Cut.freeze FindTail.descend u
  have step : Family.advance mask d done 5 = some q := by
    rw [Family.advance,pc,f,Option.map_some]
  have continueAt : Ready q.model sp cur out target (stop+4) limit := by
    change Ready (Cut.freeze FindTail.descend u).model _ _ _ _ _ _
    rw [Cut.thaw]
    apply ready par h.pending.toSearching
    rwa [←Nat.sub_sub]
  obtain ⟨k,t,path,tag,call,kept,saved⟩ := continueAt.append sep (maskCombine pre step) rfl rejected
  simp only [q,Cut.thaw] at saved
  refine ⟨k,t,path,tag,call,Keeps.trans ?_ kept,saved.trans (parentRestored par)⟩
  change Keeps _ (Cut.freeze FindTail.descend u).model.cells _ _ _
  rw [Cut.thaw,wrote]
  exact Keeps.reject back.kept

end M0.Runtime.Reloc.Family.Queries.FindNext
