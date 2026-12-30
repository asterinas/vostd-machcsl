import M0.Runtime.Kspace.Table.Boot.Inspect

/-! The level-three traversal has no recursive child calls.
The only writes outside the active boot stack are the caller's
preemption counter and the selected descriptor's lock. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {img : Image} {b : BootConfig} {m n : Memory} {s t u v : State}
    {r : FreeRAM} {a q : PAddr} {x : BitVec 32} {k : Nat}

def StackEdit (m n : Memory) := Writes m n initStackPA initStackSize

private theorem stackEdit (edit : Writes m n q k)
    (lo : initStackPA.toNat ≤ q.toNat := by decide +kernel)
    (hi : q.toNat + k ≤ initStackPA.toNat + initStackSize := by decide +kernel) :
    StackEdit m n :=
  edit.widen lo hi

def Edits (b : BootConfig) (a : PAddr) (m n : Memory) :=
  ∃ w x y z, StackEdit m w ∧ Writes w x (physical KA.preemptInfo) 4 ∧
    StackEdit x y ∧ Writes y z (Cursor.Lock.field b a) 4 ∧ StackEdit z n

theorem Edits.keep (e : Edits b a m n) {value}
    (word : Word m q k value) (stack : apart initStackPA initStackSize q k)
    (guard : apart (physical KA.preemptInfo) 4 q k)
    (lock : apart (Cursor.Lock.field b a) 4 q k) : Word n q k value := by
  obtain ⟨_,_,_,_,one,two,three,four,five⟩ := e
  exact five.keep (four.keep (three.keep (two.keep (one.keep word stack) guard) stack) lock) stack

theorem Scanned.edits (h : Scanned img b v r a x) (narrow : Cursor.wide b.limit = false) :
    ∃ s, Completed img b s r a x ∧ Edits b (a+4096) s.mem v.mem := by
  obtain ⟨_,_,dir,start,_,trace⟩ := h
  rw [narrow,ite_eq_right (by decide : false ≠ true)] at trace
  obtain ⟨s,done,_,_,⟨_,_,call,frame,find⟩,_,acquire⟩ := dir
  rw [Cursor.Find.chosen,narrow,ite_eq_right (by decide : false ≠ true)] at acquire
  obtain ⟨_,_,root,guard,range⟩ := call.edits
  obtain ⟨_,lock,save⟩ := acquire.edits
  rw [find.mem] at lock
  rw [trace.mem]
  exact ⟨s,done,_,_,_,_,stackEdit root,guard,(stackEdit range).trans (stackEdit frame.writes),
    lock,(stackEdit save).trans (stackEdit start.writes)⟩

theorem Inspected.spills (h : Inspected img b v r a x) :
    ∃ t, Scanned img b t r a x ∧ StackEdit t.mem v.mem := by
  obtain ⟨_,⟨_,⟨t,_,scan,finished,_⟩,atMap⟩,_,_,enter,test,call⟩ := h
  obtain ⟨_,pack,output⟩ := finished.edits
  obtain ⟨_,_,_,_,stage⟩ := finished.prepared
  obtain ⟨_,copy,_,_,_,_,init,request⟩ := atMap.moved
  obtain ⟨_,header,slot⟩ := init.edits
  rw [call.mem,test.mem]
  exact ⟨t,scan,((stackEdit pack).trans (stackEdit output)).trans
    (((stackEdit stage.writes).trans (stackEdit copy.writes)).trans
    (((stackEdit header).trans (stackEdit slot)).trans
    ((stackEdit request).trans (stackEdit enter.writes))))⟩

theorem Inspected.edits (h : Inspected img b v r a x) (narrow : Cursor.wide b.limit = false) :
    ∃ s, Completed img b s r a x ∧ Edits b (a+4096) s.mem v.mem := by
  obtain ⟨_,scan,stack⟩ := h.spills
  obtain ⟨s,done,_,_,_,_,one,two,three,four,five⟩ := scan.edits narrow
  exact ⟨s,done,_,_,_,_,one,two,three,four,five.trans stack⟩

end M0.Runtime.Kspace.Table.Boot
