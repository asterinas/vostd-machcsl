import M0.Runtime.Kspace.Table.Boot.Install.Leaf.Proof
import M0.Runtime.Kspace.Table.Boot.Linear.TailExit

/-! A successful empty-slot insertion restores the mapper's caller
and tail-calls move_forward. The active slot and the guard level
can differ, including a base-page guard. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear DirectMap
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

open PadIntegral (Read)

variable {exec : Bool}
variable {b : BootConfig} {s t u v w y z : State} {a word pa va : PAddr}
    {l : DirectMap.Page} {i : Nat} {n : BitVec 16} {f : Bytes}

variable {src : State} {g : Page}

abbrev cursorBase := Stack.addr cursorDepth + 48

structure Restored (b : BootConfig) (src s t z : State) (a va : PAddr)
    (l g : Page) (n : BitVec 16) : Prop where
  tail : ∃ v, DirectMap.Tail.Post v z src.regs
  ready : Forward.ReadyAt z cursorBase (Stack.addr cursorDepth) va l g
  guard : Check.Guard z.mem a cursorDepth l va
  gp : z.regs.get 3 = s.regs.get 3
  space : Walk.StackSpace z.mem
  writes : Writes t.mem z.mem (physical (DirectMap.Enter.sp cursorDepth + 24)) 8
  count : Word z.mem (Slot.pa b a 0) 2 (n+1)
  keep : ∀ {q : PAddr} {k : Nat} {val : BitVec (8*k)}, Read imageBank s.mem q k val →
    initStackPA.toNat + (cursorDepth-160+32) ≤ (physical q).toNat →
    (physical q).toNat + k ≤ initStackPA.toNat + initStackSize → Read imageBank z.mem q k val

theorem restore [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b)
    (input : Ready b s a l va pa word i n exec)
    (saved : DirectMap.Enter.Saved cursorDepth src.regs s.mem)
    (stack : src.regs.get 2 = Stack.addr cursorDepth)
    (current : Read imageBank s.mem (cursorBase + 105) 1 g.level)
    (out : Post b s t a l va pa word i n exec) :
    ∃ z, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) Linear.exitRows KA.moveForward
      (z.own cpu) ∧ Restored b src s t z a va l g n := by
  obtain ⟨w,y,located,write⟩ := out.trace
  obtain ⟨_,_,call⟩ := located.branch
  obtain ⟨z,path,v,back,tail,ready,space⟩ := exitAt (src := src) (g := g) cpu hc image access p
    input.frame (by rw [located.mem]; exact saved) stack (by rw [located.mem]; exact input.level)
    (by rw [located.mem]; exact current) (by rw [located.mem]; exact input.guard.start)
    call located.visit write
  have edit := back.writes
  rw [← tail.mem] at edit
  have keep {q : PAddr} {k : Nat} {val : BitVec (8*k)} (old : Read imageBank s.mem q k val)
      (lo : initStackPA.toNat + (cursorDepth-160+32) ≤ (physical q).toNat)
      (hi : (physical q).toNat + k ≤ initStackPA.toNat + initStackSize) :
      Read imageBank z.mem q k val := by
    rw [tail.mem]
    rw [← located.mem] at old
    exact ⟨old.1,back.aboveAt p input.frame located.visit write old.2 lo hi⟩
  refine ⟨z,path,⟨v,tail⟩,ready,⟨?_,?_,ready.value⟩,
    (back.gp located.visit write tail).trans located.gp,space,edit,
    edit.keep (out.count p) (.inl (Nat.le_trans (by decide +kernel)
      (input.frame.afterDataAt p 0 (by decide)))),keep⟩
  · apply keep input.guard.active <;> cases l with
    | base => decide +kernel
    | large j => cases j <;> decide +kernel
  apply keep input.guard.descriptor <;> cases l with
  | base => decide +kernel
  | large j => cases j <;> decide +kernel

end M0.Runtime.Kspace.Table.Boot.Install.Leaf
