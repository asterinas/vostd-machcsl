import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Address.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Scratch

/-! Follow the three saved registers and the vacant result through
the count, argument, encoder and local Entry writes. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Return
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old : PAddr}
    {d k : Nat} {n : BitVec 16}

variable {w x : State} {r : RegMap} {word : PAddr} {i : Nat}
open Setup (sp parent slots)

variable {exec : Bool} {z : State} {pa va : PAddr} {j : Nat} {l : Page}

theorem copyAt (room : Cursor.Room d)
    (setup : Setup.Post u z a d l old j)
    (count : Count.Post b z v a (parent d + 8) n)
    (item : Item.Post v w d l pa exec) (done : PageEntry.Post w x pa (Leaf.byte word) exec) :
    (physical (x.regs.get 8 + 8)).toNat = initStackPA.toNat + (Replace.depth d + 32) := by
  rw [done.keep 8 (by decide),item.keeps 8 (by decide),count.keeps 8 (by decide),
    setup.entryPtr,BitVec.add_assoc]
  exact ((Count.parentRoom room setup.lower).slot 32).2

theorem afterCount {q : PAddr} {k : Nat} {y : BitVec (8*k)}
    (room : Cursor.Room d) (lower : 320 ≤ d)
    (setup : Setup.Post u z a d l old j)
    (count : Count.Post b z v a (parent d + 8) n)
    (item : Item.Post v w d l pa exec) (done : PageEntry.Post w x pa (Leaf.byte word) exec)
    (address : Address.Post x t a i) (stored : Word v.mem q k y)
    (lo : initStackPA.toNat + (Setup.depth d + 24) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + (Replace.depth d + 32)) :
    Word t.mem q k y := by
  have layout : Setup.Layout d := ⟨room,setup.lower⟩
  have start : (physical (sp d + 8)).toNat = initStackPA.toNat + (Setup.depth d + 8) :=
    (layout.localRoom.slot 8).2
  have copied := copyAt room setup count item done
  have saved := item.writes.keep stored (.inl (by omega))
  have kept := PTE.Encode.preserves room lower item done saved (by omega)
  exact address.writes.keep kept (.inr (by omega))

theorem retained (room : Cursor.Room d) (lower : 320 ≤ d)
    (vacant : Vacant.Post b u v a d l old n j)
    (item : Item.Post v w d l pa exec) (done : PageEntry.Post w x pa (Leaf.byte word) exec)
    (address : Address.Post x t a i) : Word t.mem (physical (parent d + 8)) 1 4 := by
  obtain ⟨_,setup,count⟩ := vacant
  have loc := Count.resultAt room setup.lower
  apply afterCount room lower setup count item done address count.tag
  · unfold Replace.depth Setup.depth at *
    omega
  omega

theorem fromStack (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a) (caller : u.regs.get 2 = parent d)
    (vacant : Vacant.Post b u v a d l old n j)
    (item : Item.Post v w d l pa exec) (done : PageEntry.Post w x pa (Leaf.byte word) exec)
    (address : Address.Post x t a i) : Ready t u.regs d := by
  obtain ⟨_,setup,count⟩ := vacant
  have layout : Setup.Layout d := ⟨room,setup.lower⟩
  refine ⟨layout,(address.keeps 2 (by decide)).trans (done.stack.trans item.stack),
    caller,?_⟩
  intro c hit
  have save := setup.saved c hit
  have start : (physical (sp d + 24)).toNat = initStackPA.toNat + (Setup.depth d + 24) :=
    layout.saves.start
  have range : (physical (sp d + 24)).toNat ≤ (physical (sp d + c.2.signExtend 64)).toNat ∧
      (physical (sp d + c.2.signExtend 64)).toNat + 8 ≤ (physical (sp d + 24)).toNat + 24 :=
    of_decide_eq_true (List.all_eq_true.mp layout.saves.bounds _ (List.mem_map_of_mem hit))
  have endAt : (physical (sp d + 24)).toNat + 24 = initStackPA.toNat + Replace.depth d := by
    have top := layout.top
    have base := layout.base
    omega
  have loc := Count.resultAt room setup.lower
  have upper := (Count.parentRoom room setup.lower).upper
  have saved := count.stack p frame save.2 (.inr (by omega)) (by omega)
  exact ⟨save.1,afterCount room lower setup count item done address saved (by omega) (by omega)⟩

theorem fromAddress (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a) (prior : Replace.Post s u a d limit old va j)
    (vacant : Vacant.Post b u v a d (.large (DirectMap.first limit)) old n j)
    (item : Item.Post v w d (.large (DirectMap.first limit)) pa exec) (done : PageEntry.Post w x pa (Leaf.byte word) exec)
    (address : Address.Post x t a i) : Ready t u.regs d :=
  fromStack p room lower frame prior.stack vacant item done address

end M0.Runtime.Kspace.Table.DirectMap.PTE.Return
