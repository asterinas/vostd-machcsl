import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Again
import M0.Runtime.Kspace.Table.Boot.KernelMap.Inclusion

/-! Determine whether both kernel subtrees can be created from the actual remaining cache. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open DescriptorMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

open Chain (Chunk History)

/-- Each additional leaf table consumes one frame. Stop counting where
the verified descriptor loop stops, including a switch to a large page. -/
def credits : Nat → Chunk → Nat
  | 0, _ => 0
  | n+1, c => if Chain.proceed c then credits n c.advance else n+1

theorem remaining (n : Nat) (c : Chunk) (hist : History)
    (count : hist.inv.pending.length = n) :
    (Chain.placed n c hist).inv.pending.length = credits n c := by
  induction n generalizing c hist with
  | zero => exact count
  | succ n ih =>
    dsimp only [Chain.placed,credits]
    split
    · have one : 1 ≤ hist.inv.pending.length := by omega
      rw [(Attach.split one).1,List.length_cons,Nat.succ.injEq] at count
      exact ih c.advance (hist.push c.advance) count
    exact count

def funded (b : BootConfig) : Bool :=
  if Chain.eligible b then decide (2 ≤ credits (Chain.fuel b) (Chunk.first b)) else true

theorem capacity (h : Result img b s v r a x word parent) :
    funded b = true ↔ 2 ≤ (leftover b r a).pending.length := by
  unfold funded leftover
  split
  · rename_i yes
    have count := (Chain.Eligible.ofBool yes).left r a
    rw [Chain.history,remaining _ _ _ count,decide_eq_true_eq]
  obtain ⟨_,initial,_⟩ := h.trace
  obtain ⟨_,_,installed⟩ := initial.trace
  obtain ⟨_,ready,_⟩ := installed.trace
  exact iff_of_true rfl (Nat.le_trans (by decide) ready.enough)

structure Ready (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  first : DescriptorMap.Regions.Checked img b s t r a x word parent
  call : ∃ v, KernelMap.Called v t
  layout : DescriptorMap.Linked b r a parent
  root : TableRoot t.mem a
  idle : IdleChild b t.mem (kernelPage b r a)
  gp : t.regs.get 3 = KA.cpuLocal
  rootValue : t.regs.get 8 = Slot.va a 0
  budget : KernelMap.Budget img b t.mem a (kernelPage b r a) word (leftover b r a)
  credit : funded b = true ↔ 2 ≤ (leftover b r a).pending.length

theorem prepare (p : Plan b) (small : Cursor.wide b.limit = false)
    (h : DescriptorMap.Regions.Checked img b s t r a x word parent)
    (last : (following b).bytes = 0) : Ready img b s t r a x word parent := by
  obtain ⟨v,prev,call⟩ := h.done last
  have carry := (prev.carry p last).stack p call.writes (by decide +kernel)
  have layout := prev.linked small
  obtain ⟨idle,away⟩ := carry.pageAt layout
  exact ⟨h,⟨v,call⟩,layout,carry.root,idle,
    (call.keeps 3 (by decide)).trans (prev.done p last).2.1,
    (call.keeps 8 (by decide)).trans (prev.rootValue p last),
    ⟨carry.stock,carry.usable,by rwa [List.mem_reverse],idle.mapped⟩,capacity prev⟩


end M0.Runtime.Kspace.Table.Boot.KernelStart
