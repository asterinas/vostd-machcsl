import M0.Runtime.Kspace.Table.Cursor.New.Return.Spec

/-! Name the fields used by the caller. The four pairs come from
consecutive registers. The storage of absent payloads is transparent
to clients that only examine the presence flags. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {limit : PAddr} {m n : Memory}

private theorem offsets : ∀ i : Fin 8,
    (BitVec.ofNat 5 (10 + i.val),BitVec.ofNat 12 (8 * i.val)) ∈ locks ∧
    (BitVec.ofNat 12 (8 * i.val)).signExtend 64 = BitVec.ofNat 64 (8 * i.val) := by
  decide +kernel

namespace Post
variable (post : Post s t r d limit)
include post

theorem slot (i : Nat) (hi : i < 8) :
    Read imageBank t.mem (output d + BitVec.ofNat 64 (8 * i)) 8
      (s.regs.get (BitVec.ofNat 5 (10 + i))) := by
  obtain ⟨hit,off⟩ := offsets ⟨i,hi⟩
  have mem := List.mem_map_of_mem
    (f := fun c : BitVec 5 × BitVec 12 => (output d + c.2.signExtend 64,s.regs.get c.1)) hit
  have value := post.fields _ (List.mem_append_left _ mem)
  rw [← off]
  exact value

theorem token : Read imageBank t.mem (output d + 64) 8 (Stack.addr d + 327) :=
  post.fields (output d + 64,Stack.addr d + 327) (List.mem_append_right _ (by simp [last]))

theorem location : Read imageBank t.mem (output d + 72) 8 (Cursor.location) :=
  post.fields (output d + 72,Cursor.location) (List.mem_append_right _ (by simp [last]))

theorem start : Read imageBank t.mem (output d + 80) 8 (direct 0) :=
  post.fields (output d + 80,direct 0) (List.mem_append_right _ (by simp [last]))

theorem position : Read imageBank t.mem (output d + 88) 8 (direct 0) :=
  post.fields (output d + 88,direct 0) (List.mem_append_right _ (by simp [last]))

theorem stop : Read imageBank t.mem (output d + 96) 8 (direct limit) :=
  post.fields (output d + 96,direct limit) (List.mem_append_right _ (by simp [last]))

end Post

end M0.Runtime.Kspace.Table.Cursor.New.Return
