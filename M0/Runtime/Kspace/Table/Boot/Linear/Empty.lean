import M0.Runtime.Kspace.Table.Boot.Linear.Return
import M0.Runtime.Kspace.Table.DirectMap.Empty.Link

/-! Complete destruction on a whole-GiB boundary. All four inactive
guards skip the fallback release, so the sole lock store remains the
one performed by the DFS. The tracking bounds are still published. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u z : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def emptyRows := releaseRows ++ DirectMap.Empty.rows

structure Cleaned (b : BootConfig) (s t : State) (a word : PAddr) : Prop extends
    Released b t a word where
  zero : t.regs.get 10 = 0
  gp : t.regs.get 3 = KA.cpuLocal
  bounds : Track.Published (Track.region b) t.mem
  trace : ∃ u, Returned b s u a word ∧ DirectMap.Empty.Post u t

theorem Returned.keep {q : PAddr} {k : Nat} {val : BitVec (8*k)}
    (out : Returned b s u a word) (p : Plan b) (old : Report.Word s.mem q k val)
    (lo : initRoPA.toNat ≤ q.toNat) (hi : q.toNat + k ≤ Input.Tail.apPA.toNat) :
    Report.Word u.mem q k val := by
  obtain ⟨_,drop,_,back⟩ := out.trace
  obtain ⟨_,push,unlock⟩ := back.writes
  have high := Nat.le_trans hi (Unlock.flag_high out.frame p)
  exact unlock.keep (push.keep (drop.writes.keep old (.inl (Nat.le_trans (by decide +kernel) lo)))
    (.inl (Nat.le_trans (by decide +kernel) lo))) (.inr high)

theorem Returned.cleaned (out : Returned b t u a word) (p : Plan b)
    (gp : t.regs.get 3 = KA.cpuLocal) (pub : Track.Published (Track.region b) t.mem)
    (post : DirectMap.Empty.Post u z) : Cleaned b t z a word := by
  have published : Track.Published (Track.region b) u.mem :=
    ⟨out.keep p pub.beginAt (by decide +kernel) (by decide +kernel),
     out.keep p pub.endAt (by decide +kernel) (by decide +kernel)⟩
  have released : Released b z a word := by
    refine ⟨out.root,out.frame,out.region,?_,?_,?_,?_,
      (post.keeps 2 (by decide)).trans out.stack,(post.keeps 1 (by decide)).trans out.link,?_,?_⟩
    all_goals rw [post.mem]
    · exact out.unlocked
    · exact out.parent
    · exact out.child
    · exact out.isa
    · exact out.space
    exact out.empty
  obtain ⟨_,drop,_,back⟩ := out.trace
  exact ⟨released,post.zero,(post.keeps 3 (by decide)).trans
    (back.restored.gp.trans ((drop.keeps 3 (by decide)).trans gp)),
    by rw [post.mem]; exact published,u,out,post⟩

theorem Cleaned.keeps (out : Cleaned b t z a word) (k : BitVec 5)
    (hk : k ∈ [8,9,18,19,20,21,22,23,24,25,26,27]) : z.regs.get k = t.regs.get k := by
  obtain ⟨_,returned,checked⟩ := out.trace
  obtain ⟨_,drop,_,back⟩ := returned.trace
  have safe : ∀ j : BitVec 5, j ∈ [8,9,18,19,20,21,22,23,24,25,26,27] →
      j ≠ 10 ∧ j ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27] ∧
      j ∉ [1,2,6,10,11,12,13,14,15] := by decide +kernel
  obtain ⟨a,c,d⟩ := safe k hk
  exact (checked.keeps k a).trans ((back.restored.regs k c).trans (drop.keeps k d))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem toEmpty (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (zero : b.limit.toNat % 2^30 = 0) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Loop.finishedPC
      iprop(t.own cpu ∗ pages b real r a word) emptyRows DirectMap.Empty.exitPC
      iprop(z.own cpu ∗ pages b real r a word) ∧ Cleaned b t z a word := by
  obtain ⟨u,path,out⟩ := toReturn (rsw := rsw) (real := real) cpu hc image p cov ram h small zero
  obtain ⟨z,inspect,post⟩ := DirectMap.Empty.run (d := cursorDepth) (s := u) cpu hc image
    (Tree.access cpu hc b rsw) ⟨out.stack,out.empty⟩
  exact ⟨z,path.append (inspect.frame _),out.cleaned p h.gp (h.localPages p cov small).bounds post⟩

end M0.Runtime.Kspace.Table.Boot.Linear
