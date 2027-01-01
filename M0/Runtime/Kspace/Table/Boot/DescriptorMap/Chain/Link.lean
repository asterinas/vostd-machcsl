import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Cleanup

/-! Run until the next unsupported allocation or a completed destructor.
Every iteration uses a subset of the original descriptor program. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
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

open Install.Series (Span)
open Install.Leaf (cursorBase)
open PadIntegral (Read)
variable {root addr : PAddr} {m o : Memory} {j k : Nat}

variable {c : Chunk}

variable {hist : History}

def remaining (b : BootConfig) := (final b).advance

def checkpoint (b : BootConfig) :=
  if (remaining b).bytes = 0 then Drop.nextPC else KA.cursorMap

def program := stepRows ++ Drop.cleanupRows

theorem coveredRows : stepRows ⊆ completeRows := by
  intro site hit
  apply List.mem_append_right
  simp only [stepRows,prepareRows,installedRows,DescriptorMap.prepareRows,Descend.rows,
    List.mem_append] at hit ⊢
  grind only

structure Finished (img : Image) (b : BootConfig) (z : State) (r : FreeRAM)
    (a word parent : PAddr) : Prop where
  trace : ∃ v, Looping img b v a (node b r a parent) word (history b r a) (final b) ∧
    if (remaining b).bytes = 0 then Cleared b v z (node b r a parent) (history b r a) else z = v

theorem Finished.more (h : Finished img b z r a word parent) (live : (remaining b).bytes ≠ 0) :
    Sent z (remaining b) := by
  obtain ⟨v,loop,out⟩ := h.trace
  rw [ite_eq_right live] at out
  subst z
  obtain ⟨u,iter⟩ := loop.head.iterated
  exact ⟨u,iter.again live⟩

theorem Finished.done (h : Finished img b z r a word parent) (p : Plan b)
    (done : (remaining b).bytes = 0) :
    z.regs.get 2 = Stack.addr cursorDepth ∧ z.regs.get 3 = KA.cpuLocal ∧
    Word z.mem (Unlock.flag b (node b r a parent)) 1 0 ∧
    (∀ i < 4, Read imageBank z.mem (DirectMap.Drop.tag cursorDepth i) 8 0) ∧
    Unlocked b z.mem (node b r a parent) (history b r a) := by
  obtain ⟨v,loop,out⟩ := h.trace
  rw [ite_eq_left done] at out
  obtain ⟨sp,gp,clear,tags⟩ := out.clean.facts p
  exact ⟨sp,gp.trans loop.head.gp,clear,tags,out.locks⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem verify (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (region : Backed b) (e : Eligible b) (h : BatchMapped img b s t r a x word parent) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (endPC b)
      iprop(t.own cpu ∗ mapped b real r a word parent) program (checkpoint b)
      iprop(∃ z : State, ⌜Finished img b z r a word parent⌝ ∗
        z.own cpu ∗ assets b real r a word parent (history b r a)) := by
  have path := extend (rsw := rsw) (real := real) cpu hc image p cov ram elf small region e h
  by_cases done : (remaining b).bytes = 0
  · have eq : target (final b).advance = Drop.entry := by
      change Loop.targetPCAt .descriptors (remaining b).bytes = _
      rw [Loop.targetPCAt,ite_eq_left done]; rfl
    rw [eq] at path
    rw [checkpoint,ite_eq_left done]
    refine path.bind (own := fun v : State =>
      iprop(v.own cpu ∗ assets b real r a word parent (history b r a))) ?_
    intro v loop
    obtain ⟨z,clean,cleared⟩ := cleanup (rsw := rsw) (real := real) cpu hc image p cov ram
      small loop done
    apply clean.consequence .rfl
    iintro Hz
    iexists z
    iframe Hz
    ipureintro
    exact ⟨v,loop,by rw [ite_eq_left done]; exact cleared⟩
  have pc : checkpoint b = target (final b).advance := by
    change checkpoint b = Loop.targetPCAt .descriptors (remaining b).bytes
    rw [checkpoint,Loop.targetPCAt,ite_eq_right done,ite_eq_right done]; rfl
  rw [pc]
  apply Binary.path.consequence (Replay.Program.embedTransition path (List.subset_append_left ..)) .rfl
  iintro ⟨%v,%loop,Hv⟩
  iexists v
  iframe Hv
  ipureintro
  exact ⟨v,loop,by rw [ite_eq_right done]⟩


end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain
