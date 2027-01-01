import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk.Link

/-! A requested page below the lock level requires another
lower-level table. The active guard and the virtual slot determine
the node and PTE passed to alloc_entry. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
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
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

theorem ready (h : Entered img b s t z r a x word parent) (small : Cursor.wide b.limit = false)
    (current : livePage b = .large l) :
    Vacant b (initial z) (node b r a parent) l (descriptorStart b) := by
  have fields := h.fields small
  have level := h.supply.held.level
  rw [← liveLevel small,current] at level
  have live := h.post.current
  have request := h.post.tag
  have le := h.bound
  rw [current] at fields live le
  have frame := h.supply.held.frame
  exact ⟨⟨h.post.cursor,live,by change z.regs.get 21 ≤ _; rw [request]; exact le,h.post.bias,
    rfl,fields,frame.aligned,slotIndex _ _,slotBound _ _⟩,h.post.stack,frame,level,
    h.supply.mapped,h.post.space⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem below (h : Entered img b s t z r a x word parent) (small : Cursor.wide b.limit = false)
    (different : width b ≠ livePage b) :
    ∃ (l : Depth) (v : State), Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      (enteredPC b) iprop(z.own cpu ∗ block (node b r a parent) 4096 (fun _ => 0))
      belowRows AllocEntry.allocatePC iprop((Attach.tested v (node b r a parent) l).own cpu ∗
        block (node b r a parent) 4096 (fun _ => 0)) ∧
      Below img b s t z v r a x word parent l := by
  have neq : (width b).tag ≠ (livePage b).tag := fun eq => different (Page.tag_injective eq)
  have less : (width b).tag < (livePage b).tag := by
    have bound := h.bound
    rw [BitVec.le_def] at bound
    rw [Ne,← BitVec.toNat_inj] at neq
    rw [BitVec.lt_def]
    omega
  obtain ⟨l,current⟩ := hasChild less
  have prep := Early.run_pathWith image cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (Down.initRunFor h.post.cursor h.object.token h.object.location)
  obtain ⟨v,path,done⟩ := run (rsw := rsw) cpu hc image p cov ram (ready h small current)
  have pc : enteredPC b = Down.entry := by
    rw [enteredPC,DirectMap.Enter.targetFor,ite_eq_right neq]
    rfl
  rw [current] at less
  rw [pc]
  exact ⟨l,v,(prep.frame _).append path,h,current,less,done⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Walk
