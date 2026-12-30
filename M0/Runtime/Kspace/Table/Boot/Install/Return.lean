import M0.Runtime.Kspace.Table.Boot.Install.Spec
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return
import M0.Runtime.Kspace.Table.DirectMap.Replace.Return

/-! Return through both replacement frames after publishing an untracked
leaf. The inner return preserves memory. The outer return writes only
the vacant-result discriminant into the cursor caller's stack. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {b : BootConfig} {s t u v w z y : State} {a word limit old pa va : PAddr}
    {d i j : Nat} {n : BitVec 16}

theorem aboveAfterWrite (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a)
    (vacant : Vacant.Post b u v a d limit old n j) (item : Item.Post v w d limit pa)
    (done : PageEntry.Post w z pa (Leaf.byte word)) (address : Address.Post z y a i)
    {q : PAddr} {k : Nat} {x : BitVec (8*k)} (oldWord : Word u.mem q k x)
    (lo : initStackPA.toNat + (DirectMap.Replace.depth d + 48) ≤ q.toNat)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize) : Word y.mem q k x := by
  obtain ⟨_,setup,count⟩ := vacant
  have layout : Setup.Layout d := ⟨room,setup.lower⟩
  have base : (physical (Setup.sp d + 8)).toNat =
      initStackPA.toNat + (Setup.depth d + 8) := (layout.localRoom.slot 8).2
  have copied := Return.copyAt room setup count item done
  have loc := Count.resultAt room setup.lower
  have earlier : Setup.depth d ≤ DirectMap.Replace.depth d := by
    unfold Setup.depth DirectMap.Replace.depth
    omega
  have pushed := setup.above room oldWord (by omega)
  have counted := count.stack p frame pushed (.inl (by omega)) hi
  have filled := item.writes.keep counted (.inl (by omega))
  have encoded := DirectMap.PTE.Encode.preserves room lower item done filled (by omega)
  exact address.writes.keep encoded (.inl (by omega))

theorem savedAfterWrite (p : Plan b) (room : Cursor.Room d) (lower : 320 ≤ d)
    (frame : Slot.Frame b a) (prior : DirectMap.Replace.Post s u a d limit old va j)
    (vacant : Vacant.Post b u v a d limit old n j) (item : Item.Post v w d limit pa)
    (done : PageEntry.Post w z pa (Leaf.byte word)) (address : Address.Post z y a i) :
    DirectMap.Replace.Prologue.Saved (DirectMap.Replace.depth d) s.regs y.mem := by
  have area := DirectMap.Replace.Prologue.area (DirectMap.Replace.layout room prior.lower)
  have start : (physical (Setup.parent d + 48)).toNat =
      initStackPA.toNat + (DirectMap.Replace.depth d + 48) := area.start
  have upper := (Count.parentRoom room (by omega)).upper
  intro c hit
  have range : (physical (Setup.parent d + 48)).toNat ≤
      (physical (Setup.parent d + c.2.signExtend 64)).toNat ∧
      (physical (Setup.parent d + c.2.signExtend 64)).toNat + 8 ≤
        (physical (Setup.parent d + 48)).toNat + 48 :=
    of_decide_eq_true (List.all_eq_true.mp area.bounds _ (List.mem_map_of_mem hit))
  have before : PadIntegral.Read imageBank u.mem (Setup.parent d + c.2.signExtend 64) 8
      (s.regs.get c.1) := prior.saved c hit
  have retained := aboveAfterWrite p room lower frame vacant item done address before.2
    (by omega) (by omega)
  exact ⟨before.1,retained⟩

namespace Install

theorem Post.entryReady (h : Post b s t a pa word i n) (p : Plan b) (frame : Slot.Frame b a) :
    ∃ u, DirectMap.Replace.Post s u a cursorDepth b.limit 0 (direct pa) i ∧
      Return.Ready t u.regs cursorDepth ∧
      Word t.mem (physical (Setup.parent cursorDepth + 8)) 1 4 := by
  obtain ⟨_,⟨_,⟨u,_,prior,vacant,item⟩,done⟩,address⟩ := h
  have lower : 320 ≤ cursorDepth := by decide +kernel
  exact ⟨u,prior,Return.fromAddress p cursorRoom lower frame prior vacant item done address,
    Return.retained cursorRoom lower vacant item done address⟩

theorem Post.replaceReady (h : Post b s t a pa word i n) (p : Plan b) (frame : Slot.Frame b a)
    (stack : s.regs.get 2 = DirectMap.Enter.sp cursorDepth)
    (prior : DirectMap.Replace.Post s u a cursorDepth b.limit 0 (direct pa) i)
    (back : Return.Post t v u.regs) :
    DirectMap.Replace.Return.Ready v s.regs cursorDepth := by
  obtain ⟨_,⟨_,⟨_,_,call,vacant,item⟩,done⟩,address⟩ := h
  have lower : 320 ≤ cursorDepth := by decide +kernel
  have save := savedAfterWrite p cursorRoom lower frame call vacant item done address
  refine ⟨cursorRoom,by decide +kernel,?_,stack,?_,?_,?_,?_⟩
  · rw [back.regs]; exact prior.stack
  · rw [back.regs]; exact prior.receiver
  · rw [back.mem]; exact Return.retained cursorRoom lower vacant item done address
  · rw [back.mem]; exact save
  rw [back.mem]
  exact fun ok => address.writes.has (done.writes.has (item.space ok))

def returnRows := DirectMap.PTE.Return.rows ++ DirectMap.Replace.Return.rows

def Returned (b : BootConfig) (s t j : State) (a pa : PAddr) (i : Nat) : Prop :=
  ∃ u v, DirectMap.Replace.Post s u a cursorDepth b.limit 0 (direct pa) i ∧
    Return.Post t v u.regs ∧ v.mem = t.mem ∧ DirectMap.Replace.Return.Post v j s.regs cursorDepth

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem returns (p : Plan b) (frame : Slot.Frame b a) (post : Post b s t a pa word i n)
    (stack : s.regs.get 2 = DirectMap.Enter.sp cursorDepth)
    (link : jumpPc (s.regs.get 1) = DirectMap.Branch.replaceReturn) :
    ∃ j, Binary.path phys K cpu cfg Write.exitPC (t.own cpu) returnRows
      DirectMap.Branch.replaceReturn (j.own cpu) ∧ Returned b s t j a pa i := by
  obtain ⟨u,prior,ready,_⟩ := post.entryReady p frame
  obtain ⟨v,entry,back⟩ := Return.run cpu hc image access ready
  rw [Return.link prior] at entry
  obtain ⟨j,path,out⟩ := DirectMap.Replace.Return.run cpu hc image access
    (post.replaceReady p frame stack prior back)
  rw [link] at path
  exact ⟨j,entry.append path,u,v,prior,back,back.mem,out⟩

end Install
end M0.Runtime.Kspace.Table.Boot
