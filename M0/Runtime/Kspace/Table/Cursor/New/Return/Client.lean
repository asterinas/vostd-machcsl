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

variable {source lo hi baseVA : PAddr} {g : Pack.Guard}

theorem ofRestored (layout : Layout d) (stop : t.regs.get 9 = hi)
    (start : t.regs.get 19 = lo) (restored : Dfs.Restored t u (d-240))
    (pack : Pack.PostAt u v a d source hi g) (caller : r.get 2 = Stack.addr d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r u.mem) :
    ReadyAt v r d source lo hi g.level :=
  ⟨layout,pack.stack,pack.output,pack.level,
    (pack.keeps 9 (by decide)).trans ((restored.regs 9 (by decide)).trans stop),
    (pack.keeps 19 (by decide)).trans ((restored.regs 19 (by decide)).trans start),
    pack.locals,pack.space,caller,pack.saved layout saved⟩

theorem fromPackAt (p : Plan b) (ready : Cursor.Lock.ReadyAt b s a limit x d source lo hi)
    (lock : Cursor.Lock.PostAt b s t a limit x d source lo hi baseVA)
    (restored : Dfs.Restored t u (d-240))
    (pack : Pack.PostAt u v a d source hi (Pack.directGuard limit)) (caller : r.get 2 = Stack.addr d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r s.mem) :
    ReadyAt v r d source lo hi (Cursor.level limit) :=
  ofRestored ready.layout lock.ending lock.origin restored pack caller
    (Pack.savedAfterDfs p ready lock restored saved)

theorem fromPack (p : Plan b) (ready : Cursor.Lock.Ready b s a limit x d)
    (lock : Cursor.Lock.Post b s t a limit x d) (restored : Dfs.Restored t u (d-240))
    (pack : Pack.Post u v a limit d) (caller : r.get 2 = Stack.addr d)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r s.mem) : Ready v r d limit :=
  fromPackAt p ready lock restored pack caller saved

structure ObjectAt (m : Memory) (a : PAddr) (d : Nat) (source lo hi : PAddr) (g : Pack.Guard)
    (base : PAddr := output d) (va : PAddr := lo) : Prop where
  tags : ∀ i < 4, Read imageBank m (base + BitVec.ofNat 64 (16 * i)) 8 (g.tag i)
  payload : ∀ i < 4, ∃ x, Read imageBank m (base + BitVec.ofNat 64 (16 * i + 8)) 8 x
  guard : Read imageBank m (base + BitVec.ofNat 64 (16 * g.index + 8)) 8 (Slot.va a 0)
  token : Read imageBank m (base + 64) 8 (Stack.addr d + 327)
  location : Read imageBank m (base + 72) 8 source
  start : Read imageBank m (base + 80) 8 va
  position : Read imageBank m (base + 88) 8 lo
  stop : Read imageBank m (base + 96) 8 hi
  level : Read imageBank m (base + 104) 1 (g.level.setWidth 8)
  current : Read imageBank m (base + 105) 1 (g.level.setWidth 8)

abbrev Object (m : Memory) (a limit : PAddr) (d : Nat) (base : PAddr := output d)
    (va : PAddr := direct 0) :=
  ObjectAt m a d Cursor.location (direct 0) (direct limit) (Pack.directGuard limit) base va

theorem Object.tag {base va : PAddr} (obj : Object m a limit d base va) :
    ∀ i < 4, Read imageBank m (base + BitVec.ofNat 64 (16 * i)) 8 (Pack.active limit i) :=
  obj.tags

theorem PostAt.objectAt (post : PostAt s t r d source lo hi g.level)
    (pack : Pack.PostAt u s a d source hi g) : ObjectAt t.mem a d source lo hi g := by
  refine ⟨?_,?_,?_,post.token,post.location,post.start,post.position,post.stop,post.level,post.current⟩
  · intro i bound
    have found := post.slot (2 * i) (by omega)
    rw [pack.result i bound,show 8 * (2 * i) = 16 * i by omega] at found
    exact found
  · intro i bound
    have found := post.slot (2 * i + 1) (by omega)
    rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega] at found
    exact ⟨_,found⟩
  have found := post.slot (2 * g.index + 1) (by have := g.bound; omega)
  rw [show 8 * (2 * g.index + 1) = 16 * g.index + 8 by omega] at found
  rw [← pack.descriptor]
  exact found

theorem Post.object (post : Post s t r d limit) (pack : Pack.Post u s a limit d) :
    Object t.mem a limit d :=
  post.objectAt pack

end M0.Runtime.Kspace.Table.Cursor.New.Return
