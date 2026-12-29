import M0.Runtime.Metadata.Borrow.Mapping.Read
import M0.Runtime.Metadata.Borrow.Tree.Count

/-! At a present pointer the code decodes the installed child and
reads its next slot. The prefix invariant supplies the page bounds
and rules out a conflicting mapping at the leaf. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

open Captured (target)

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {s u t : State}
    {i a pa pc exit word : PAddr} {l : Level} {bank : RamBank}
    {tree : Tree.Model} {n : Nat} {goal : Cursors → Goal}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {cpu : CPU} {real : BootImage}

variable {upper : Tree.Top} {mid : Tree.Middle} {leaf : Tree.Leaf}

theorem lastHit (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (it : Iteration b i word tree)
    (live : Live b c s i) (supply : Supply b c r)
    (policy : Policy s word) (trail : Tree.Trail tree (target b i) upper mid leaf)
    (p3 : Page b upper.page) (p2 : Page b mid.page) (p1 : Page b leaf.page)
    (input : s.regs.get 10 = Encode.encoded leaf.page 0)
    (cont : Later cpu cfg K real b i word n exit goal) :
    path cpu cfg K real b (Follow.entry .last) s
      (Tree.putLeaf upper mid (target b i) (some leaf)) r c n exit goal := by
  have view := Tree.leafRead (GF := GF) upper mid leaf (target b i)
  rw [it.before.freshSlot p coverage it.bound trail] at view
  refine follow hc ram access p p1 live input .last view ?_
  intro u post after ok addr
  rw [Follow.miss]
  have carry := policy.keep (u := u) (by rw [post.mem]; exact .refl _)
  exact write hc image ram access p coverage it after supply carry trail p3 p2 p1 ok addr cont

theorem middleHit (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (it : Iteration b i word (some upper))
    (live : Live b c s i) (supply : Supply b c r)
    (policy : Policy s word) (hit : upper.get (Tree.index3 (target b i)) = some mid)
    (input : s.regs.get 10 = Encode.encoded mid.page 0)
    (cont : Later cpu cfg K real b i word n exit goal) :
    path cpu cfg K real b (Follow.entry .middle) s
      (Tree.putMiddle upper (target b i) (some mid)) r c
      (Tree.cost (some upper) (target b i) + n) exit goal := by
  have p3 := it.before.top.page rfl
  have p2 := (it.before.mid (target b i)).page (t := mid) hit
  refine follow hc ram access p p2 live input .middle (Tree.lastRead upper mid (target b i)) ?_
  intro u post after ok addr
  have carry := policy.keep (u := u) (by rw [post.mem]; exact .refl _)
  have picked : Tree.Acquire Tree.empty (upper.get (Tree.index3 (target b i))) mid :=
    hit.symm ▸ .existing mid
  cases found : mid.get (Tree.index2 (target b i)) with
  | none =>
    have two : Tree.cost (some upper) (target b i) = 1 := by
      simp [Tree.cost,Tree.middle,Tree.leaf,hit,found]
    rw [Tree.pointer,Follow.miss,two,Nat.add_comm]
    exact lastMiss hc image ram access p coverage it ⟨after,supply,ok,addr⟩ carry
      (.existing upper) picked p3 p2 found cont
  | some leaf =>
    have old : Tree.leaf (some upper) (target b i) = some leaf := by
      simp [Tree.leaf,Tree.middle,hit,found]
    have zero : Tree.cost (some upper) (target b i) = 0 := by
      simp [Tree.cost,old,Tree.middle,hit]
    have p1 := (it.before.low (target b i)).page old
    have value := post.word (by decide)
    rw [found,Tree.pointer] at value
    have same : Tree.putLeaf upper mid (target b i) (some leaf) =
        Tree.putMiddle upper (target b i) (some mid) := by
      rw [Tree.putLeaf,← found,Tree.Table.same]
    rw [Tree.pointer,Follow.hit _ p1,zero,Nat.zero_add,← same]
    have got : Tree.Acquire Tree.blank (mid.get (Tree.index2 (target b i))) leaf :=
      found.symm ▸ .existing leaf
    exact lastHit hc image ram access p coverage it after supply carry
      ⟨.existing upper,picked,got⟩ p3 p2 p1 value cont

theorem rootHit (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (ram : b.ram.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (coverage : Descriptor.covered b) (it : Iteration b i word (some upper))
    (live : Live b c s i) (supply : Supply b c r)
    (policy : Policy s word) (input : s.regs.get 10 = Encode.encoded upper.page 0)
    (cont : Later cpu cfg K real b i word n exit goal) :
    path cpu cfg K real b Lookup.hitPC s (some upper) r c
      (Tree.cost (some upper) (target b i) + n) exit goal := by
  have p3 := it.before.top.page rfl
  refine follow hc ram access p p3 live input .root (Tree.middleRead upper (target b i)) ?_
  intro u post after ok addr
  have carry := policy.keep (u := u) (by rw [post.mem]; exact .refl _)
  cases hit : upper.get (Tree.index3 (target b i)) with
  | none =>
    have two : Tree.cost (some upper) (target b i) = 2 := by
      simp [Tree.cost,Tree.middle,Tree.leaf,hit]
    rw [Tree.pointer,Follow.miss,two,Nat.add_comm]
    exact middleMiss hc image ram access p coverage it ⟨after,supply,ok,addr⟩ carry
      (.existing upper) p3 hit cont
  | some mid =>
    have p2 := (it.before.mid (target b i)).page (t := mid) hit
    have value := post.word (by decide)
    rw [hit,Tree.pointer] at value
    have same : Tree.putMiddle upper (target b i) (some mid) = some upper := by
      rw [Tree.putMiddle,← hit,Tree.Table.same]
    rw [Tree.pointer,Follow.hit _ p2]
    have branch := middleHit hc image ram access p coverage it after supply carry hit value cont
    rw [same] at branch
    exact branch

end M0.Runtime.Metadata.Borrow.Mapping
