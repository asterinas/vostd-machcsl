import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Select
import M0.Runtime.Kspace.Table.Boot.Linear.TailCursor

/-! At iteration i, the cursor and the count in the locked descriptor
match exactly i occupied slots. The caller has already tested the length
and issued a request if any bytes remain. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

structure Live (img : Image) (b : BootConfig) (m : Memory) (r : FreeRAM)
    (a word : PAddr) (i : Nat) : Prop where
  state : TailState img b m r a word (BitVec.ofNat 16 i)
  cursor : TailCursor b m r a (pos b i)

structure IteratorFrame (s : State) : Prop where
  stack : s.regs.get 2 = Stack.addr cursorDepth
  space : Walk.StackSpace s.mem

theorem IteratorFrame.afterTest {pa n : PAddr} (pre : IteratorFrame z)
    (post : Loop.Post z t cursorDepth pa n) : IteratorFrame t := by
  unfold Loop.Post at post
  split at post
  · rw [post]; exact ⟨pre.stack,pre.space⟩
  obtain ⟨_,_,_,_,sent⟩ := post
  exact ⟨sent.stack,sent.space⟩

structure Ready (img : Image) (b : BootConfig) (t : State) (r : FreeRAM)
    (a word : PAddr) (i : Nat) : Prop extends Live img b t.mem r a word i where
  gp : t.regs.get 3 = KA.cpuLocal
  frame : IteratorFrame t
  test : ∃ z, Loop.Post z t cursorDepth (pos b i) (left b i)

theorem start (entry : Reached img b s u r a x word) (p : Plan b)
    (small : Cursor.wide b.limit = false) (out : Continued img b s u t r a x word) :
    Ready img b t r a word 1 := by
  obtain ⟨z,move,test⟩ := out.trace
  obtain ⟨_,_,_,back,moved⟩ := move.trace
  obtain ⟨_,one,two⟩ := moved.edits
  have frame : IteratorFrame z := ⟨moved.stack,fun ok => two.has (one.has (back.space ok))⟩
  refine ⟨⟨out.state,?_⟩,out.gp,frame.afterTest test,z,?_⟩
  · rw [(first b).1]
    exact out.cursor p entry small
  rw [(first b).1,(first b).2.1]
  exact test

theorem Ready.sent {l : Page} (h : Ready img b t r a word i) (ne : left b i ≠ 0)
    (eq : Loop.selected (pos b i) (left b i) = l) :
    ∃ v, Invoke.Next.Ready v cursorDepth (pos b i) (direct (pos b i)) (left b i) l ∧
      Invoke.Next.Post v t cursorDepth (pos b i) (direct (pos b i)) (left b i) l := by
  obtain ⟨_,test⟩ := h.test
  rw [Loop.Post,ite_eq_right ne] at test
  obtain ⟨v,before,_,_,post⟩ := test
  rw [eq] at before post
  exact ⟨v,before,post⟩

theorem Ready.enter {l : Page} (h : Ready img b t r a word i) (base : Cursor.Range b.limit)
    (hi : i ≤ slots b) (ne : left b i ≠ 0) (eq : Loop.selected (pos b i) (left b i) = l)
    (le : l.tag ≤ Cursor.Dfs.Start.Depth.third.tag) :
    DirectMap.Enter.ReadyFor t cursorDepth b.limit (pos b i) l (tailPage b) .third := by
  obtain ⟨_,_,post⟩ := h.sent ne eq
  exact DirectMap.Enter.fromRequestFor cursorRoom (range base hi) (by decide +kernel) ne eq post
    h.cursor.fields le

theorem Live.below {m m' : Memory} {q : PAddr} (h : Live img b m r a word i)
    (p : Plan b) (edit : Writes m m' q k)
    (low : q.toNat+k ≤ initStackPA.toNat + cursorDepth) : Live img b m' r a word i :=
  ⟨h.state.keep p edit (Nat.le_trans low (by decide +kernel)),
    h.cursor.keep fun old lo _ => edit.keep old (.inl (Nat.le_trans low lo))⟩

theorem Live.again (h : Live img b z.mem r a word i) (p : Plan b) (gp : z.regs.get 3 = KA.cpuLocal)
    (frame : IteratorFrame z)
    (out : Loop.Post z t cursorDepth (pos b i) (left b i)) : Ready img b t r a word i := by
  refine ⟨?_,(Loop.post_gp out).trans gp,frame.afterTest out,z,out⟩
  unfold Loop.Post at out
  split at out
  · rw [out]; exact h
  obtain ⟨_,_,mem,_,sent⟩ := out
  rw [← mem] at h
  exact ⟨h.state.keep p sent.writes (by decide +kernel),
    h.cursor.keep fun old _ hi => sent.writes.keep old (.inr (Nat.le_trans hi (by decide +kernel)))⟩

def stop (b : BootConfig) := Loop.targetPC (left b (slots b))
def pc (b : BootConfig) (i : Nat) := Loop.targetPC (left b i)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (img : Image) (b : BootConfig) (s : State) (r : FreeRAM)
    (a word : PAddr) (i : Nat) : Binary.Contract GF where
  entry := pc b i
  exitPC := stop b
  code := continuedRows
  pre := iprop(s.own cpu ∗ block (tailFrame b r a) 4096 (table b word i))
  post := iprop% ∃ z : State, ⌜Ready img b z r a word (slots b) ∧ savedBounds z = savedBounds s⌝ ∗
    z.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b))

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
