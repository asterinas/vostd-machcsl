import M0.Runtime.Kspace.Table.Boot.KernelMap.Return
import M0.Runtime.Kspace.Table.Boot.KernelMap.Args.Link
import M0.Runtime.Kspace.Table.DirectMap.Object
import M0.Runtime.Kspace.Table.DirectMap.Preserve
import M0.Runtime.WordCopy.Link

/-! Reconstitute the kernel cursor after the third copy. Its source
frame is reused for the iterator, outside the 106-byte active object. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DescriptorMap.Regions (kernelLength)
open Iris Iris.BI Iris.ProofMode
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u z : State} {a child : PAddr} {f : Bytes}
open DescriptorMap
open DescriptorMap.Attach (spent fresh)
open DescriptorMap.Regions (location)
open Linear Linear.Fill

variable {v w : State} {img : Image} {word : PAddr} {inv : Cached.Inventory} {real : BootImage}

abbrev cursor (m : Memory) (inv : Cached.Inventory) :=
  Cursor.New.Return.ObjectAt m (leaf inv) cursorDepth location KA.kernelBase stop guard
    (Stack.addr cursorDepth + 48)

structure Live (img : Image) (b : BootConfig) (m : Memory) (a word : PAddr)
    (inv : Cached.Inventory) : Prop extends Active img b m a word inv where
  object : cursor m inv

theorem Live.keep {m n : Memory} {q : PAddr} {k : Nat}
    (h : Live img b m a word inv) (p : Plan b) (edit : Writes m n q k)
    (high : q.toNat + k ≤ initStackPA.toNat + initStackSize)
    (outside : apart q k (physical (Stack.addr cursorDepth + 48)) 106) :
    Live img b n a word inv :=
  ⟨h.toActive.stack p edit high,DirectMap.objectKeepAt cursorRoom h.object edit outside⟩

structure Copied (img : Image) (b : BootConfig) (u : State) (a word : PAddr)
    (inv : Cached.Inventory) : Prop extends Live img b u.mem a word inv where
  gp : u.regs.get 3 = KA.cpuLocal
  rootValue : u.regs.get 8 = Slot.va a 0
  ready : Largest.Ready u cursorDepth (cursorDepth+184) KA.linked.physBase KA.kernelBase kernelLength
  ra : u.regs.get 1 = Args.returnPC

def copyRows := (Cursor.Copy.Call.kernel.rows ++ WordCopy.rows) ++ Args.rows

theorem validRange : Largest.Valid KA.linked.physBase KA.kernelBase kernelLength := by
  constructor <;> decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (ram : b.ram.Within machine.ram)
include hc image p ram

theorem copy (h : Called s t) (built : Built img b t z a child word f inv)
    (root : t.regs.get 8 = Slot.va a 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DescriptorMap.Regions.returnPC
      (z.own cpu) copyRows Largest.entry
      iprop(∃ u : State, ⌜Copied img b u a word inv⌝ ∗ u.own cpu) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨_,_,post⟩ := built.trace
  obtain ⟨_,_,_,_,_,pack,out⟩ := post.trace
  have args := Cursor.Copy.fromCallerAt cursorRoom h.stack pack out
  obtain ⟨u,stagePath,stage⟩ := Cursor.Copy.runAt cpu hc image access .kernel args
  obtain ⟨v,memcpy,done⟩ := WordCopy.run cpu hc image access p ram (stage.memcpy args.room)
  have addr : jumpPc (u.regs.get 1) = Args.entry := by rw [stage.link]; decide +kernel
  rw [addr] at memcpy
  obtain ⟨base,size,_⟩ := DescriptorMap.Regions.kernelLevel h
  have ready := Args.afterCopy args ((out.regs 9 (by decide)).trans h.physical)
    ((out.regs 18 (by decide)).trans base) ((out.regs 19 (by decide)).trans size) stage done
  obtain ⟨q,path,call⟩ := Args.run cpu hc image access ready
  have restored := call.init.objectAt (GF := GF) built.object args stage done
  apply ((stagePath.append memcpy).append path).consequence .rfl
  unfold State.own
  iintro ⟨Hr,Hm⟩
  ihave %obj := restored $$ Hm
  iexists q
  iframe Hr Hm
  ipureintro
  have gp := call.gp.trans ((done.keeps 3 (by decide)).trans ((stage.keeps 3 (by decide)).trans built.gp))
  have value := call.root.trans ((done.keeps 8 (by decide)).trans
    ((stage.keeps 8 (by decide)).trans ((out.regs 8 (by decide)).trans root)))
  have live := built.toActive.stack p stage.writes (by decide +kernel)
  have fresh := live.stack p done.writes (by decide +kernel)
  exact ⟨⟨fresh.stack p call.writes (by decide +kernel),obj⟩,gp,value,
    call.arguments cursorRoom (by decide +kernel) validRange,call.ra⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap
