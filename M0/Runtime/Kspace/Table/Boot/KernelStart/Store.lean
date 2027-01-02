import M0.Runtime.Kspace.Table.Boot.KernelStart.Invoke
import M0.Runtime.Kspace.Table.Boot.KernelMap.Install.Link
import M0.Runtime.Kspace.Table.Boot.Install.Series.Link
import M0.Runtime.Kspace.Table.Boot.Install.Series.Lookup

/-! Run the page loop on the image. Preserve the root, both pointer pages, the pool and the descriptor mapping. -/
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

open KernelMap (batch)

def contents (inv : Cached.Inventory) (word : PAddr) :=
  (batch inv word).table (batch inv word).steps

theorem entryValue (inv : Cached.Inventory) (word : PAddr) (i : Nat) :
    Table.Enter.selected (contents inv word) i =
      if i < 144 then PageEntry.value ((batch inv word).target i) (Borrow.Leaf.byte word) true
      else 0 := by
  obtain ⟨first,size,_⟩ := KernelMap.batchSize inv word
  rw [contents,Install.Series.slotValue,first,size]
  simp only [Nat.zero_le,true_and,Nat.sub_zero,Nat.zero_add]
  rfl

theorem decoded (inv : Cached.Inventory) (word : PAddr) (i : Nat) (bound : i < 144) :
    let pte := Table.Enter.selected (contents inv word) i
    ((pte <<< 2) &&& Borrow.Setup.ppnMask) = (batch inv word).target i ∧
      (pte &&& 1023) = if PageEntry.enabled (Borrow.Leaf.byte word) then 0xef else 0x2f := by
  have h := KernelMap.batchValid inv word
  have ok : i < (batch inv word).steps := by rw [(KernelMap.batchSize inv word).2.1]; exact bound
  have out := h.decode ok (Nat.le_refl _)
  rw [(KernelMap.batchSize inv word).1,Nat.zero_add] at out
  exact out

structure Stored (img : Image) (b : BootConfig) (t : State) (a word : PAddr)
    (inv : Cached.Inventory) : Prop where
  trace : ∃ u, KernelMap.Live img b u.mem a word inv ∧
    Install.Series.Result b (batch inv word) u t (batch inv word).steps
  root : t.regs.get 8 = Slot.va a 0

def storeRows := DirectMap.Enter.rows ++ Install.Series.rowsAt .kernel

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem store (h : KernelMap.Mapping img b s a word inv) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.cursorMap
      iprop(s.own cpu ∗ block (KernelMap.leaf inv) 4096 (fun _ => 0))
      storeRows (Loop.finishedPCAt .kernel)
      iprop(∃ t : State, ⌜Stored img b t a word inv⌝ ∗
        t.own cpu ∗ block (KernelMap.leaf inv) 4096 (contents inv word)) := by
  obtain ⟨u,path,ready,live,saved⟩ := KernelMap.enterBatch (rsw := rsw) cpu hc image p h
  have write := Install.Series.run (rsw := rsw) cpu hc image p cov ram
    (KernelMap.batchValid inv word) ready
  rw [(KernelMap.batchSize inv word).2.2.2.2,show (batch inv word).node = KernelMap.leaf inv from rfl] at write
  unfold contents
  apply ((path.frame _).append write).consequence .rfl
  iintro ⟨%t,%out,Hown,Htable⟩
  iexists t
  iframe Hown Htable
  ipureintro
  exact ⟨⟨u,live,out⟩,(out.savedRoot saved).trans h.rootValue⟩

end M0.Runtime.Kspace.Table.Boot.KernelStart
