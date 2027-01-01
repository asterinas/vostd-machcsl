import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Nested
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Publish

/-! A fresh guard stands in for the locked existing level-three
table. The four stores (spill, DFS frame, guard array and return
value) leave both the new lock and the allocator inventory intact. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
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

theorem acquired (p : Plan b) (cov : Descriptor.covered b)
    (small : Cursor.wide b.limit = false) (h : Probed img b s t r a x word)
    (fresh : Allocate.Locked img b t u r a word) {q : State}
    (done : Complete img b s q r a x word)
    (post : Cursor.New.Locked.Post b u z (Allocate.guardPage b r a) cursorDepth
      DirectMap.Next.location (descriptorStart b) (descriptorEnd b) (Allocate.choice b) q.regs) :
    Published img b s z r a x word (Allocate.guardPage b r a) (Allocate.choice b)
      (Allocate.inventory b r a) := by
  obtain ⟨v,w,y,sent,dfs,pack,out⟩ := post.trace
  have supply : Supply img b u.mem a (Allocate.guardPage b r a) word (Allocate.choice b)
      (Allocate.inventory b r a) :=
    ⟨fresh.held,fresh.count,fresh.mapped,fresh.stock,fresh.usable,fresh.away,Allocate.enough b r a,fresh.waiting⟩
  have gp := dfs.restored.gp.trans (sent.gp.trans (fresh.gp.trans (h.resources p cov small).2.1))
  exact published p done gp ((supply.stack p sent.writes (by decide +kernel)).stack p
    dfs.writes (by decide +kernel)) pack out

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem completeLock (small : Cursor.wide b.limit = false) (h : Probed img b s t r a x word)
    (go : lower b = true) (fresh : Allocate.Locked img b t u r a word) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Lock.savePC
      iprop(u.own cpu ∗ block (Allocate.guardPage b r a) 4096 (fun _ => 0))
      Cursor.New.Locked.rows DirectMap.Next.returnPC
      iprop(z.own cpu ∗ block (Allocate.guardPage b r a) 4096 (fun _ => 0)) ∧
      Published img b s z r a x word (Allocate.guardPage b r a) (Allocate.choice b)
        (Allocate.inventory b r a) := by
  obtain ⟨q,done,stack,ra,saved⟩ := h.caller p small
  obtain ⟨z,path,post⟩ := Cursor.New.Locked.run (rsw := rsw) cpu hc image p cov ram
    (fresh.ready p small go) fresh.mapped stack (fresh.saved saved)
  have addr : jumpPc (q.regs.get 1) = DirectMap.Next.returnPC := by rw [ra]; decide +kernel
  rw [addr] at path
  exact ⟨z,path,acquired p cov small h fresh done post⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
