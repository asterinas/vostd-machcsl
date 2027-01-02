import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Bounds
import M0.Runtime.Kspace.Table.DirectMap.Object
import M0.Runtime.Kspace.Table.DirectMap.Preserve
import M0.Runtime.WordCopy.Link

/-! The descriptor branch returns via the second cursor-copy site.
Recover the 106-byte cursor from the register header and the memcpy
suffix, including both level bytes in the final doubleword. -/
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

abbrev cursor (b : BootConfig) (m : Memory) (child : PAddr) (g : Pack.Guard) :=
  Return.ObjectAt m child cursorDepth DirectMap.Next.location (descriptorStart b)
    (descriptorEnd b) g (Stack.addr cursorDepth + 48)

def copyRows := (Cursor.Copy.Call.descriptors.rows ++ WordCopy.rows) ++ Largest.Caller.rows

structure Copied (img : Image) (b : BootConfig) (s t : State) (a child word : PAddr)
    (g : Pack.Guard) (inv : Cached.Inventory) : Prop where
  object : cursor b t.mem child g
  gp : t.regs.get 3 = KA.cpuLocal
  root : t.regs.get 8 = Slot.va a 0
  supply : Supply img b t.mem a child word g inv
  trace : ∃ u v tag m n k, Cursor.Copy.PostAt .descriptors s u cursorDepth tag m n k ∧
    WordCopy.Post u v (Stack.addr cursorDepth + 80) (Stack.addr cursorDepth + 240) 10 ∧
    Largest.Caller.Post v t cursorDepth (base b) (descriptorStart b) (length b) tag m n k ∧
    v.regs.get 18 = length b + base b

theorem Copied.ready (h : Copied img b s t a child word g inv) (p : Plan b)
    (small : Cursor.wide b.limit = false) (region : Backed b) :
    Largest.Ready t cursorDepth (cursorDepth+8) (base b) (descriptorStart b) (length b) ∧
      t.regs.get 1 = Largest.Caller.returnPC := by
  obtain ⟨_,v,_,_,_,_,_,_,call,high⟩ := h.trace
  have ok := arguments p small region
  exact ⟨call.arguments cursorRoom (by rw [high]; exact ok.2) (by decide +kernel) ok.1,call.ra⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p ram

theorem copy (small : Cursor.wide b.limit = false)
    (h : Published img b s z r a x word child g inv) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Next.returnPC
      (z.own cpu) copyRows Largest.entry iprop(∃ q : State, ⌜Copied img b z q a child word g inv⌝ ∗ q.own cpu) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨_,start,stop,va,len⟩ := h.registers p small
  obtain ⟨tag,m,n,k,args⟩ := h.ready p small
  obtain ⟨u,stagePath,stage⟩ := Cursor.Copy.runAt cpu hc image access .descriptors args
  obtain ⟨v,memcpy,done⟩ := WordCopy.run cpu hc image access p ram (stage.memcpy args.room)
  have addr : jumpPc (u.regs.get 1) = Largest.Caller.entry := by rw [stage.link]; decide +kernel
  rw [addr] at memcpy
  have ready := Largest.Caller.afterCopy args start va len stage done
  obtain ⟨q,path,out⟩ := Largest.Caller.run cpu hc image access ready
  have restored := out.init.objectAt (GF := GF) h.object args stage done
  apply ((stagePath.append memcpy).append path).consequence .rfl
  unfold State.own
  iintro ⟨Hr,Hm⟩
  ihave %obj := restored $$ Hm
  iexists q
  iframe Hr Hm
  ipureintro
  have gp := out.gp.trans ((done.keeps 3 (by decide)).trans ((stage.keeps 3 (by decide)).trans h.gp))
  have live := h.supply.stack p stage.writes (by decide +kernel)
  have fresh := live.stack p done.writes (by decide +kernel)
  have root := out.root.trans ((done.keeps 8 (by decide)).trans
    ((stage.keeps 8 (by decide)).trans (h.rootValue p small)))
  exact ⟨obj,gp,root,fresh.stack p out.writes (by decide +kernel),u,v,tag,m,n,k,stage,done,out,
    (done.keeps 18 (by decide)).trans ((stage.keeps 18 (by decide)).trans stop)⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
