import M0.Runtime.Kspace.Table.Boot.Linear.TailReturn
import M0.Runtime.Kspace.Table.Boot.Install.GP
import M0.Runtime.Kspace.Table.Boot.Linear.Partial
import M0.Runtime.Kspace.Table.DirectMap.Tail
import M0.Runtime.Kspace.Table.DirectMap.Forward.Spec

/-! The descent writes the cursor's current level at byte 104, leaving
the original lock level at byte 105. The two replacement returns and
the mapper's tail call restore the original iterator registers before
moving the cursor. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Cursor.Dfs.Start (Depth)
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 2600000

variable {exec : Bool}
variable {b : BootConfig} {s t u v w y j z src : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {step : DirectMap.Resume.Step}

def exitRows := Install.returnRows ++ DirectMap.Tail.rows

structure AtMove (img : Image) (b : BootConfig) (s t v : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ src, Result img b s src r a x word ∧ TailRequest b src (tailPage b) ∧
    ∃ j, DirectMap.Tail.Post j v src.regs ∧
      Writes t.mem j.mem (physical (DirectMap.Enter.sp cursorDepth + 24)) 8
  ready : DirectMap.Forward.ReadyAt v (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth)
    (direct (offset (count b))) (tailPage b) (.large .third)
  space : Walk.StackSpace v.mem
  gp : v.regs.get 3 = KA.cpuLocal

theorem AtMove.writes (h : AtMove img b s t v r a x word) :
    Writes t.mem v.mem (physical (DirectMap.Enter.sp cursorDepth + 24)) 8 := by
  obtain ⟨_,_,_,_,tail,edit⟩ := h.trace
  rw [tail.mem]
  exact edit

private structure Carried (src : State) (m : Memory) : Prop where
  saved : DirectMap.Enter.Saved cursorDepth src.regs m
  current : Read imageBank m (Stack.addr cursorDepth + 48 + 105) 1 Depth.third.level

private theorem Carried.resume (hold : Carried src t.mem)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va child 0) step) :
    Carried src z.mem := by
  obtain ⟨_,level,guard⟩ := post.writes
  have preserve {q : PAddr} {n : Nat} {val : BitVec (8*n)}
      (old : Read imageBank t.mem q n val)
      (away : apart (physical (Stack.addr cursorDepth + 48 + 104)) 1 (physical q) n ∧
        apart (physical (Stack.addr cursorDepth + 48 + step.offset)) 16 (physical q) n) :
      Read imageBank z.mem q n val :=
    ⟨old.1,guard.keep (level.keep old.2 away.1) away.2⟩
  refine ⟨?_,preserve hold.current (by cases step <;> decide +kernel)⟩
  intro c hit
  have sep : ∀ e ∈ DirectMap.Enter.slots,
      apart (physical (Stack.addr cursorDepth + 48 + 104)) 1
        (physical (DirectMap.Enter.sp cursorDepth + e.2.signExtend 64)) 8 ∧
      apart (physical (Stack.addr cursorDepth + 48 + step.offset)) 16
        (physical (DirectMap.Enter.sp cursorDepth + e.2.signExtend 64)) 8 := by
    cases step <;> decide +kernel
  exact preserve (hold.saved c hit) (sep c hit)

private theorem Carried.nested (hold : Carried src z.mem)
    (deep : Deeper b z w (newPage b r a)) (attached : Reattached img b w j r a word) :
    Carried src j.mem := by
  refine ⟨?_,attached.read deep hold.current⟩
  intro c hit
  have bounds : ∀ e ∈ DirectMap.Enter.slots,
      (physical entrySP).toNat + 24 ≤
        (physical (DirectMap.Enter.sp cursorDepth + e.2.signExtend 64)).toNat ∧
      (physical (DirectMap.Enter.sp cursorDepth + e.2.signExtend 64)).toNat + 8 ≤
        initStackPA.toNat + initStackSize := by decide +kernel
  exact attached.read deep (hold.saved c hit) (bounds c hit).1 (bounds c hit).2

private theorem Resumed.inputs (resumed : Resumed img b s u t r a word)
    (p : Plan b) (cov : Descriptor.covered b) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0) :
    ∃ src, Result img b s src r a x word ∧ TailRequest b src (tailPage b) ∧
      ∃ z w y child, Slot.Frame b child ∧ Carried src w.mem ∧
        Read imageBank w.mem (Stack.addr cursorDepth + 48 + 104) 1 (tailPage b).level ∧
        CheckedSlot b z w child (tailPage b) ∧ SlotCall b w y (tailPage b) ∧
        TailWrite b y t child word (tailPage b) := by
  obtain ⟨first,z,h,post,branch⟩ := resumed.trace
  obtain ⟨src,result,saved⟩ := (h.request p entry small rest).2
  have req := (result.2.tailRequest (Cursor.Range.ofPlan p cov) rest).2
  have current : Read imageBank first.mem (Stack.addr cursorDepth + 48 + 105) 1
      (Cursor.Lock.byteLevel b.limit) := (h.cursor p entry small).1.object.current
  have lvl : Cursor.Lock.byteLevel b.limit = Depth.third.level := by
    rw [Cursor.Lock.byteLevel,Cursor.level,small]
    rfl
  rw [lvl] at current
  have initial : Carried src first.mem := ⟨saved,current⟩
  have hold := initial.resume post
  refine ⟨src,result,req,?_⟩
  unfold tailPage
  split
  next enough =>
    rw [ite_eq_left enough] at branch
    obtain ⟨w,y,args,visit,write⟩ := branch.trace
    refine ⟨z,w,y,_,(h.inventory p cov entry small).child.frame,?_,?_,args,visit,write⟩
    · rw [args.mem]; exact hold
    rw [args.mem]; exact post.level
  next short =>
    rw [ite_eq_right short] at branch
    obtain ⟨w,j,y,q,deep,attached,after,visit,write⟩ := branch.trace
    obtain ⟨v,step,args⟩ := after.trace
    obtain ⟨_,_,_,second,_,_,_,_⟩ := attached.trace
    obtain ⟨_,_,_,_,_,served⟩ := second.pick
    refine ⟨v,y,q,_,served.input.frame,?_,?_,args,visit,write⟩
    · rw [args.mem]; exact (hold.nested deep attached).resume step
    rw [args.mem]; exact step.level

variable {pre : State} {pa va : PAddr} {i : Nat} {n : BitVec 16} {l : Page}

theorem TailReturned.gp {caller : RegMap} (done : TailReturned w y t j) (visit : Install.Leaf.Visit w y l va i)
    (write : Install.Insert.Post b y t child l pa word i n exec)
    (tail : DirectMap.Tail.Post j v caller) : v.regs.get 3 = w.regs.get 3 := by
  obtain ⟨_,_,save,read,pass⟩ := visit.trace
  have back : j.regs.get 3 = t.regs.get 3 := done.regs 3
  rw [tail.keeps 3 (by decide) (by decide),back,write.gp,pass.keeps 3 (by decide),
    read.keeps 3 (by decide),save.keeps 3 (by decide)]

theorem exitAt {g : Page} [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (frame : Slot.Frame b child)
    (saved : DirectMap.Enter.Saved cursorDepth src.regs w.mem)
    (stack : src.regs.get 2 = Stack.addr cursorDepth)
    (level : Read imageBank w.mem (Stack.addr cursorDepth + 48 + 104) 1 l.level)
    (current : Read imageBank w.mem (Stack.addr cursorDepth + 48 + 105) 1 g.level)
    (position : Read imageBank w.mem (Stack.addr cursorDepth + 48 + 80) 8 va)
    (call : SlotBranch pre w) (visit : Install.Leaf.Visit w y l va i)
    (write : Install.Insert.Post b y t child l pa word i n exec) :
    ∃ v, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) exitRows KA.moveForward
      (v.own cpu) ∧ ∃ j, TailReturned w y t j ∧ DirectMap.Tail.Post j v src.regs ∧
        Forward.ReadyAt v (Stack.addr cursorDepth + 48) (Stack.addr cursorDepth)
          va l g ∧ Walk.StackSpace v.mem := by
  obtain ⟨j,back,done⟩ := tailReturnAt cpu hc image access p frame call visit write
  have kept := done.savedAt p frame visit write saved
  have ready : DirectMap.Tail.Ready j src.regs cursorDepth :=
    ⟨by decide +kernel,done.stack,stack,kept,done.result⟩
  obtain ⟨v,go,tail⟩ := DirectMap.Tail.run cpu hc image access ready
  have keep {q : PAddr} {k : Nat} {val : BitVec (8*k)}
      (old : Read imageBank w.mem q k val)
      (lo : initStackPA.toNat + (cursorDepth-160+32) ≤ (physical q).toNat := by decide +kernel)
      (hi : (physical q).toNat + k ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
      Read imageBank v.mem q k val := by
    rw [tail.mem]
    exact ⟨old.1,done.aboveAt p frame visit write old.2 lo hi⟩
  have space : Walk.StackSpace v.mem := by rw [tail.mem]; exact done.space
  exact ⟨v,back.append go,j,done,tail,
    ⟨tail.stack.trans stack,tail.cursor.trans (done.cursorAt call),by decide +kernel,
      space (by decide +kernel),keep level,keep current,keep position,
      by decide +kernel,by decide +kernel,by decide +kernel⟩,space⟩

theorem exitTail [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (cov : Descriptor.covered b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) (resumed : Resumed img b s u t r a word) :
    ∃ v, Binary.path phys K cpu cfg PTE.Write.exitPC (t.own cpu) exitRows KA.moveForward
      (v.own cpu) ∧ AtMove img b s t v r a x word := by
  obtain ⟨src,result,req,z,w,y,child,frame,hold,level,args,visit,write⟩ :=
    resumed.inputs p cov entry small rest
  obtain ⟨_,_,call⟩ := args.trace
  obtain ⟨v,path,j,back,tail,ready,space⟩ := exitAt (g := .large .third) (src := src) cpu hc image access p frame
    hold.saved req.stack level hold.current args.guard.start call visit write.post
  exact ⟨v,path,⟨src,result,req,j,tail,back.writes⟩,ready,space,
    (back.gp visit write.post tail).trans args.gp⟩

end M0.Runtime.Kspace.Table.Boot.Linear
