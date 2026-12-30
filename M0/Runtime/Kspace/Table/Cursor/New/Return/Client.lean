import M0.Runtime.Kspace.Table.Cursor.New.Return.View
import M0.Runtime.Kspace.Table.Cursor.New.Pack.Client

/-! Read the constructed cursor without exposing the saved-register
layout. The three inactive records have zero tags and unspecified
payloads. Exactly one payload points at the descriptor chosen for DFS. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {limit : PAddr} {m n : Memory}

variable {a : PAddr} {b : BootConfig} {x : BitVec 32} {v : State}

theorem fromPack (p : Plan b) (ready : Cursor.Lock.Ready b s a limit x d)
    (lock : Cursor.Lock.Post b s t a limit x d) (restored : Dfs.Restored t u (d-240))
    (pack : Pack.Post u v a limit d) (caller : r.get 2 = Stack.addr d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r s.mem) : Ready v r d limit :=
  ⟨ready.layout,pack.stack,pack.output,pack.level,
    (pack.keeps 9 (by decide)).trans ((restored.regs 9 (by decide)).trans lock.ending),
    (pack.keeps 19 (by decide)).trans ((restored.regs 19 (by decide)).trans lock.origin),
    pack.locals,pack.space,caller,pack.saved ready.layout
      (Pack.savedAfterDfs p ready lock restored saved)⟩

structure Object (m : Memory) (a limit : PAddr) (d : Nat) (base : PAddr := output d)
    (va : PAddr := direct 0) : Prop where
  tag : ∀ i < 4, Read imageBank m (base + BitVec.ofNat 64 (16 * i)) 8 (Pack.active limit i)
  payload : ∀ i < 4, ∃ x, Read imageBank m (base + BitVec.ofNat 64 (16 * i + 8)) 8 x
  guard : Read imageBank m
    (base + BitVec.ofNat 64 (16 * Pack.selected limit + 8)) 8 (Slot.va a 0)
  token : Read imageBank m (base + 64) 8 (Stack.addr d + 327)
  location : Read imageBank m (base + 72) 8 Cursor.location
  start : Read imageBank m (base + 80) 8 va
  position : Read imageBank m (base + 88) 8 (direct 0)
  stop : Read imageBank m (base + 96) 8 (direct limit)
  level : Read imageBank m (base + 104) 1 (Cursor.Lock.byteLevel limit)
  current : Read imageBank m (base + 105) 1 (Cursor.Lock.byteLevel limit)

theorem Post.object (post : Post s t r d limit) (pack : Pack.Post u s a limit d) :
    Object t.mem a limit d := by
  refine ⟨?_,?_,?_,post.token,post.location,post.start,post.position,post.stop,post.level,post.current⟩
  · intro i hi
    have found := post.slot (2 * i) (by omega)
    rw [pack.result i hi,show 8 * (2 * i) = 16 * i by omega] at found
    exact found
  · intro i hi
    have found := post.slot (2 * i + 1) (by omega)
    rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega] at found
    exact ⟨_,found⟩
  have desc := pack.descriptor
  unfold Pack.selected
  split <;> rename_i which
  · rw [ite_eq_left which] at desc
    rw [← desc]; exact post.slot 7 (by decide)
  rw [ite_eq_right which] at desc
  rw [← desc]; exact post.slot 5 (by decide)

end M0.Runtime.Kspace.Table.Cursor.New.Return
