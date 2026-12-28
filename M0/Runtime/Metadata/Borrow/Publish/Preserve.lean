import M0.Runtime.Metadata.Borrow.Writeback.Spec
import M0.Runtime.Metadata.Borrow.Publish.Spec

/-! Ordinary memory writes by the three DFS invocations stay inside
their stack frames. The two pointer stores affect the separate translation
resource. In particular the lock and the empty tag survive the return. -/
namespace M0.Runtime.Metadata.Borrow.Publish
open MachCSL LeanRV64D M0.Early Allocation
open Unwind (rootSP childSP localSP)

set_option maxRecDepth 65536
set_option maxHeartbeats 330000

variable {s t u v x z : State}

def stackBase := physical (localSP + (-96))
def stackBytes : Nat := 3 * 96

private theorem push {p : PAddr} (h : Walk.Post s t) (ptr : s.regs.get 2 = p)
    (bounds : Walk.callee.all (fun i =>
      let a := physical (p + (-96) + i.2.signExtend 64)
      decide (stackBase.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ stackBase.toNat + stackBytes)) = true :=
      by decide +kernel) :
    Writes s.mem t.mem stackBase stackBytes := by
  refine ⟨h.shape,?_⟩
  intro a k val old sep
  apply h.keep old
  intro item hi
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hi
  have lim := of_decide_eq_true (List.all_eq_true.mp bounds i mem)
  change apart (physical (s.regs.get 2 + (-96) + i.2.signExtend 64)) 8 a k
  rw [ptr]
  unfold apart at *
  omega

private theorem conversion {p page : PAddr} {flags : BitVec 8}
    (upd : Update.Post s z) (enc : Encode.Result z t page flags)
    (ptr : z.regs.get 2 = p)
    (bounds : stackBase.toNat ≤ (Update.area p).toNat ∧
      (Update.area p).toNat + 16 ≤ stackBase.toNat + stackBytes ∧
      stackBase.toNat ≤ (physical (p + (-16))).toNat ∧
      (physical (p + (-16))).toNat + 16 ≤ stackBase.toNat + stackBytes :=
      by decide +kernel) :
    Writes s.mem t.mem stackBase stackBytes := by
  have update := upd.writes
  have encode := enc.writes
  rw [← upd.stack,ptr] at update
  rw [Encode.slot,Encode.localSP,ptr] at encode
  exact (update.widen bounds.1 bounds.2.1).trans (encode.widen bounds.2.2.1 bounds.2.2.2)

private theorem descent {p : PAddr} (walk : Walk.Post s t) (sp : u.regs.get 2 = t.regs.get 2)
    (ptr : s.regs.get 2 = p) : u.regs.get 2 = p + (-96) := by
  rw [sp,walk.regs]
  exact congrArg (fun a : PAddr => a + (-96)) ptr

private theorem beforeStore (h : Traversal.AtStore s t) (ptr : s.regs.get 2 = rootSP) :
    Writes s.mem t.mem stackBase stackBytes := by
  obtain ⟨z,entered,enc⟩ := h
  obtain ⟨a,u,v,y,w,out,root,call,parent,second,frame,done,upd⟩ := entered.trace
  have child : u.regs.get 2 = childSP := descent root call.stack ptr
  have localPtr : y.regs.get 2 = localSP := descent parent second.stack child
  have same : out.mem = w.mem := by
    simp only [done.mem,Skip.advance,(Walk.lastCursor second frame).2.2.2]
  have stores := conversion upd enc.toResult (p := localSP) entered.sp
  rw [same] at stores
  have first := push root ptr
  have middle := push parent child
  rw [← call.mem] at first
  rw [← second.mem] at middle
  exact ((first.trans middle).trans (push frame localPtr)).trans stores

theorem stackWrites (back : Writeback.Post s x) :
    Writes s.mem x.mem stackBase stackBytes := by
  obtain ⟨t,q,w,store,unwind,call,done⟩ := back.trace
  obtain ⟨z,upd,enc⟩ := call.conversion
  have last := conversion upd enc (p := childSP) (upd.stack.trans unwind.stack)
  rw [unwind.mem] at last
  rw [done.mem]
  exact (beforeStore store call.top).trans last

theorem afterWriteback (locked : Acquire.Post u v) (root : Root.Post v s)
    (back : Writeback.Post s x) (slot : Has u.mem (Acquire.tagPA + 8) 8) :
    Ready x KA.rootPageTable := by
  have writes := stackWrites back
  rw [root.mem] at writes
  refine ⟨?_,?_,writes.has (locked.writes.has slot),
    writes.keep locked.empty (by decide +kernel),writes.keep locked.held (by decide +kernel)⟩
  · exact (back.saved (9,72) (by decide +kernel)).trans (by rw [root.regs]; rfl)
  exact (back.saved (18,64) (by decide +kernel)).trans (by rw [root.regs,locked.regs]; rfl)

end M0.Runtime.Metadata.Borrow.Publish
