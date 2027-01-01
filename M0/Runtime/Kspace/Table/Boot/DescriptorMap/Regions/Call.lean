import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Range
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Order

/-! Join the selector branches at the shared Cursor::new call.
Only the two stack words holding the interval have changed. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

open DirectMap.Next (forward mask covered order)
variable {d : Nat} {pa len offset bytes : PAddr}

open PadIntegral (core move)

private def arguments (t : State) (d : Nat) :=
  let sp := Stack.addr d
  let r := (t.regs.set 12 (PcRel.upper setupPC location)).set 10 (sp+208)
  let r := ((r.set 11 sp).set 13 location).set 12 (sp+327)
  let r := (r.set 14 (sp+32)).set 1 (PcRel.upper callPC exitPC)
  State.mk (r.set 1 returnPC) t.mem

private theorem argsRun (stack : t.regs.get 2 = Stack.addr d) :
    Early.run setupPC t setup imageBank = some (exitPC,arguments t d) := by
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [core 12 (PcRel.upper setupPC location),
    Steps.addi (Stack.addr d + 208) (by exact congrArg (· + 208) stack),
    move (Stack.addr d) (by exact stack),core 13 location,
    Steps.addi (Stack.addr d + 327) (by exact congrArg (· + 327) stack),
    Steps.addi (Stack.addr d + 32) (by exact congrArg (· + 32) stack),
    core 1 (PcRel.upper callPC exitPC)]
  kernel_rfl

private theorem argsKeeps (t : State) (d : Nat) (k : BitVec 5)
    (other : k ∉ [1,10,11,12,13,14]) : (arguments t d).regs.get k = t.regs.get k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,e,f,g⟩ := other
  simp only [arguments,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right e,ite_eq_right f,ite_eq_right g]

theorem cursorExecute (h : Request s d i pa len offset) :
    ∃ u, Route cursorSites foundPC s exitPC u ∧ Called s u d pa len offset := by
  let t := prepared s d pa len offset
  let n := covered (offset + pa) len
  let w := selected t n
  obtain ⟨mem,level,kept⟩ := selectedPost t n
  have stack : w.regs.get 2 = Stack.addr d := (kept 2 (by decide) (by decide)).trans h.stack
  have orderRun := selectRun (s := t) (bytes := n) rfl rfl
  have path := (Route.exactRun (prepareRun h)).append
    (orderRun.append (.exactRun (argsRun stack)))
  obtain ⟨first,last,edits⟩ := preparedWords h
  have eq : (arguments w d).mem = t.mem := mem
  have delta : Writes s.mem (arguments w d).mem (Cursor.lo d) 16 := by rw [eq]; exact edits
  refine ⟨_,path,stack,rfl,rfl,rfl,rfl,rfl,level,rfl,
    kept 9 (by decide) (by decide),kept 18 (by decide) (by decide),
    kept 19 (by decide) (by decide),?_,?_,?_,fun hit => delta.has (h.space hit),delta⟩
  · rw [eq]; exact first
  · rw [eq]; exact last
  intro k other
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,e,f,g,j,l,x,y⟩ := other
  rw [argsKeeps _ _ _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨a,c,e,f,g,j⟩)]
  exact (kept k c l).trans (preparedKeeps _ _ _ _ _ _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨b,c,e,f,x,y⟩))

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
