import M0.Runtime.Kspace.Table.DirectMap.Next.Prepare
import M0.Runtime.Kspace.Table.DirectMap.Next.Select

/-! The new request uses the previous SP but a distinct callsite,
location and range. In particular, the return address is [215]. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Next
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (core move)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t : State} {d : Nat} {start : PAddr}

def withArgs (t : State) (d : Nat) :=
  let sp := Stack.addr d
  let r := (t.regs.set 12 (PcRel.upper setupPC location)).set 10 (sp+208)
  let r := ((r.set 11 sp).set 13 location).set 12 (sp+327)
  let r := (r.set 14 (sp+32)).set 1 (PcRel.upper callPC exitPC)
  State.mk (r.set 1 returnPC) t.mem

theorem argsRun (stack : t.regs.get 2 = Stack.addr d) :
    Early.run setupPC t setup imageBank = some (exitPC,withArgs t d) := by
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [core 12 (PcRel.upper setupPC location),
    Steps.addi (Stack.addr d + 208) (by exact congrArg (· + 208) stack),
    move (Stack.addr d) (by exact stack),core 13 location,
    Steps.addi (Stack.addr d + 327) (by exact congrArg (· + 327) stack),
    Steps.addi (Stack.addr d + 32) (by exact congrArg (· + 32) stack),
    core 1 (PcRel.upper callPC exitPC)]
  kernel_rfl

def result (s : State) (d : Nat) (start : PAddr) :=
  withArgs (chosen (prepared s d start) (covered (base start) (length s.regs))) d

private theorem suffix {n : PAddr} (stack : t.regs.get 2 = Stack.addr d)
    (source : t.regs.get 10 = n) (upper : t.regs.get 12 = n >>> 39) :
    Route (alternatives ++ setup) sizePC t exitPC (withArgs (chosen t n) d) := by
  have kept := (tuned t n).2.2 2 (by decide) (by decide) (by decide)
  have last := argsRun (kept.trans stack)
  exact (select source upper).append (.exactRun last)

private theorem output (r : RegMap) (a len : PAddr) :
    (compared r a len).get 10 = covered a len ∧
    (compared r a len).get 12 = covered a len >>> 39 ∧
    ∀ k : BitVec 5, k ≠ 10 → k ≠ 12 → (compared r a len).get k = r.get k := by
  refine ⟨rfl,rfl,?_⟩
  intro k j h
  simp only [compared,RegMap.get,RegMap.set,ite_eq_right j,ite_eq_right h]

theorem execute (h : Ready s d start) :
    Route (prepare ++ (alternatives ++ setup)) entry s exitPC (result s d start) := by
  have out := output (endpoints s.regs start) (base start) (length s.regs)
  have stack := (out.2.2 2 (by decide) (by decide)).trans h.stack
  have last := suffix (t := prepared s d start) (n := covered (base start) (length s.regs))
    (d := d) stack out.1 out.2.1
  exact (Route.exactRun (prepareRun h)).append last

private theorem collected (h : Ready s d start)
    (mem : t.mem = (prepared s d start).mem)
    (level : t.regs.get 15 = order (covered (base start) (length s.regs)))
    (kept : ∀ k : BitVec 5, k ≠ 10 → k ≠ 11 → k ≠ 15 →
      t.regs.get k = (prepared s d start).regs.get k) :
    Post s (withArgs t d) d start := by
  have prev := (output (endpoints s.regs start) (base start) (length s.regs)).2.2
  obtain ⟨first,last,edits⟩ := preparedWords h
  have delta : Writes s.mem t.mem (Cursor.lo d) 16 := by rw [mem]; exact edits
  have earlier (k : BitVec 5) (a : k ≠ 10) (b : k ≠ 11) (c : k ≠ 12) (d' : k ≠ 15) :=
    (kept k a b d').trans (prev k a c)
  refine ⟨(earlier 2 (by decide) (by decide) (by decide) (by decide)).trans h.stack,
    rfl,rfl,rfl,rfl,rfl,level,rfl,earlier 19 (by decide) (by decide) (by decide) (by decide),
    earlier 20 (by decide) (by decide) (by decide) (by decide),?_,?_,?_,
    fun hit => delta.has (h.space hit),delta⟩
  · simp only [withArgs,mem]; exact first
  · simp only [withArgs,mem]; exact last
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,e,f,g,i,j,l⟩ := hk
  simp only [withArgs,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right e,ite_eq_right f,ite_eq_right g]
  change t.regs.get k = s.regs.get k
  rw [earlier k b c e i]
  simp only [endpoints,RegMap.get,RegMap.set,ite_eq_right b,ite_eq_right c,
    ite_eq_right j,ite_eq_right l]

theorem post (h : Ready s d start) : Post s (result s d start) d start := by
  let n := covered (base start) (length s.regs)
  have vals := tuned (prepared s d start) n
  exact collected (t := chosen (prepared s d start) n) h vals.1 vals.2.1 vals.2.2

end M0.Runtime.Kspace.Table.DirectMap.Next
