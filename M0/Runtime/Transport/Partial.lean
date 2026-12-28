import M0.Runtime.Transport.Header

/-! Partial views of the structure and string blocks. The header and the
surviving slices are compared byte by byte. Unrepresented bytes remain
arbitrary as long as the decoded RAM and hart count still agree. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early

namespace View

abbrev Pieces := List Interval

def slice (s : Span) (p : Interval) : Span :=
  ⟨BitVec.ofNat 64 (s.base.toNat + p.start),p.len,fun j => s.bytes (p.start + j)⟩

def restrict (xs : Pieces) (s : State) : State :=
  match s.mem with
  | head :: tree :: rest => ⟨s.regs,head :: (xs.map (slice tree) ++ rest)⟩
  | _ => s

def valid (xs : Pieces) (pa : PAddr) (d : File) : Bool :=
  xs.all fun p => decide (p.start + p.len ≤ d.size ∧ pa.toNat + p.start < 2^64)

def agree (xs : Pieces) (d e : File) :=
  ∀ p ∈ xs, ∀ j < p.len, Dtb.byte d (p.start + j) = Dtb.byte e (p.start + j)

theorem tree {xs : Pieces} {pa : PAddr} {d e : File} (ok : valid xs pa d = true)
    (len : d.size = e.size) (h : agree xs d e) :
    Submem (xs.map (slice ⟨pa,d.size,Dtb.byte d⟩)) [ ⟨pa,e.size,Dtb.byte e⟩ ] := by
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  obtain ⟨endp,top⟩ := of_decide_eq_true (List.all_eq_true.mp ok p hp)
  refine ⟨_,List.mem_cons_self,?_⟩
  simp only [Subspan, Interval.inside, area, slice, BitVec.toNat_ofNat, Nat.mod_eq_of_lt top,
    Nat.add_sub_cancel_left]
  exact ⟨⟨by omega,by omega⟩, h p hp⟩

end View

namespace Input
open View

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {a b : Board} {d e : File} {pa : PAddr} {fw fw' : Nat}
    (i : Input a.hw d pa fw) (j : Input b.hw e pa fw')

/-- The matching contract concerns only inputs. No machine state, path,
or property of the kernel output occurs here. -/
structure Match (xs : Pieces) : Prop where
  size : d.size = e.size
  bank : i.config.ram = j.config.ram
  count : i.config.harts = j.config.harts
  header : SameHeader d e
  kept : agree xs d e

variable {i j} {xs : Pieces}

theorem Match.ap (h : Match (a := a) (b := b) i j xs) : Tail.apSize i.config = Tail.apSize j.config := by
  unfold Tail.apSize
  rw [h.count]

theorem Match.areas (h : Match (a := a) (b := b) i j xs) (img : Image) :
    (@commonStart a d pa fw i img).mem.map area = (@commonStart b e pa fw' j img).mem.map area := by
  rw [@commonStart_eq a d pa fw i img 0, @commonStart_eq b e pa fw' j img 0]
  simp only [tailBody, List.map_cons, area, h.size, h.ap]

theorem Match.body (h : Match (a := a) (b := b) i j xs)
    (ok : valid xs pa d = true) (img : Image) (ra : PAddr) (r q g : RegMap) :
    Submem (restrict xs ⟨g, @tailBody a d pa fw i img ra r q⟩).mem
      (@tailBody b e pa fw' j img ra r q) := by
  simp only [restrict, tailBody, h.header.stack, h.ap]
  apply Submem.cons (Subspan.refl _)
  refine Submem.append (tree ok h.size h.kept) ?_
  have saved (u : PAddr) :
      Subspan ⟨u,56,Tail.fromWords (record pa d)⟩ ⟨u,56,Tail.fromWords (record pa e)⟩ :=
    Subspan.equal (h.header.packed pa)
  repeat' first
    | apply Submem.cons (saved _)
    | apply Submem.cons (Subspan.refl _)
    | exact Submem.refl _

theorem Match.related (h : Match (a := a) (b := b) i j xs)
    (ok : valid xs pa d = true) (img : Image)
    (small : View.separated (restrict xs (@commonStart a d pa fw i img)).mem)
    (full : View.separated (@commonStart a d pa fw i img).mem) :
    simulation.holds (restrict xs (@commonStart a d pa fw i img)) (@commonStart b e pa fw' j img) := by
  have large : View.separated (@commonStart b e pa fw' j img).mem := by
    unfold View.separated
    rw [← h.areas]
    exact full
  refine ⟨?_,relate small large ?_⟩
  all_goals
    rw [@commonStart_eq a d pa fw i img 0, @commonStart_eq b e pa fw' j img 0]
    simp only [h.header.chosen, h.header.result, h.header.regs]
  · rfl
  exact h.body ok img _ _ _ _

end Input
end M0.Runtime
