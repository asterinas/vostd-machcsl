import M0.Runtime.Metadata.Borrow.Stores
import M0.Runtime.Metadata.Borrow.Segment.Steps

/-! Consume a stack store in the middle of a sequence of unrelated
instructions. The frame facts apply to each write in execution order. -/
namespace M0.Runtime.Metadata.Borrow
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open M0.Early.Instruction (execute)

variable {m : Memory} {va x : PAddr} {xs : Stores}

theorem CanStore.tail (h : CanStore m ((va,x)::xs)) :
    CanStore (put (physical va) 8 x m) xs :=
  (CanStore.split (us := [(va,x)]) h).2

theorem Segment.save {pc npc : PAddr} {r : RegMap} {rest : List Instruction}
    {rt : Reg} {k : BitVec 12} (h : CanStore m ((va,x)::xs))
    (addr : r.get 2 + k.signExtend 64 = va := by rfl)
    (val : r.get rt = x := by rfl) :
    execute imageBank pc ⟨r,m⟩ (⟨pc,npc,.store .sd 2 rt k⟩::rest) =
      execute imageBank npc ⟨r,put (physical va) 8 x m⟩ rest := by
  obtain ⟨ok,slot⟩ := h _ List.mem_cons_self
  exact Segment.store (op := .sd) ok slot x addr val

end M0.Runtime.Metadata.Borrow
