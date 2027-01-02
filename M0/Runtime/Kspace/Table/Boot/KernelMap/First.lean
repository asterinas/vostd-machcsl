import M0.Runtime.Kspace.Table.Boot.KernelMap.Copy
import M0.Runtime.Kspace.Table.Largest.Next.Link

/-! largest_pages writes above the live cursor. The first kernel
mapping then selects a 4 KiB page and stores the kernel attributes
in the request passed to cursor_map. -/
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

open DirectMap (Page largest)
open PadIntegral (Read)

def firstRows := copyRows ++ (Largest.rows ++ Largest.Next.rowsAt .kernel)

theorem fits : Page.base.Fits KA.linked.physBase KA.kernelBase kernelLength := by
  decide +kernel

theorem width : largest KA.linked.physBase KA.kernelBase kernelLength = .base := by
  kernel_rfl

structure Mapping (img : Image) (b : BootConfig) (u : State) (a word : PAddr)
    (inv : Cached.Inventory) : Prop extends Live img b u.mem a word inv where
  gp : u.regs.get 3 = KA.cpuLocal
  rootValue : u.regs.get 8 = Slot.va a 0
  call : ∃ v, Largest.Next.PostAt .kernel v u cursorDepth KA.linked.physBase KA.kernelBase kernelLength

theorem Mapping.sent (h : Mapping img b u a word inv) :
    ∃ v, DirectMap.Invoke.Next.ReadyAt .kernel v cursorDepth
        KA.linked.physBase KA.kernelBase kernelLength .base ∧
      DirectMap.Invoke.Next.PostAt .kernel v u cursorDepth
        KA.linked.physBase KA.kernelBase kernelLength .base := by
  obtain ⟨_,post⟩ := h.call
  obtain ⟨v,ready,done,_⟩ := post.trace
  rw [width] at ready done
  exact ⟨v,ready,done⟩

theorem Mapping.stack (h : Mapping img b u a word inv) : u.regs.get 2 = Stack.addr cursorDepth := by
  obtain ⟨_,_,out⟩ := h.sent
  exact out.stack

theorem Mapping.space (h : Mapping img b u a word inv) : Walk.StackSpace u.mem := by
  obtain ⟨_,_,out⟩ := h.sent
  exact out.space

theorem Mapping.args (h : Mapping img b u a word inv) :
    u.regs.get 12 = 4096 ∧
    Read imageBank u.mem (Stack.addr cursorDepth + 209) 1 1 ∧
    Read imageBank u.mem (Stack.addr cursorDepth + 210) 2 0x704 ∧
    Read imageBank u.mem (Stack.addr cursorDepth + 216) 8 KA.linked.physBase := by
  obtain ⟨_,_,out⟩ := h.sent
  exact ⟨out.width,out.level,out.flags,out.address⟩

theorem Copied.request (h : Copied img b t a word inv) (p : Plan b)
    (iter : Largest.Post t v cursorDepth (cursorDepth+184) KA.linked.physBase KA.kernelBase kernelLength)
    (call : Largest.Next.PostAt .kernel v u cursorDepth KA.linked.physBase KA.kernelBase kernelLength) :
    Mapping img b u a word inv := by
  obtain ⟨m,push,write⟩ := iter.edits
  have one := h.toLive.keep p push (by decide +kernel) (by decide +kernel)
  have two := one.keep p write (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,sent,_,gp⟩ := call.trace
  exact ⟨two.keep p call.edits (by decide +kernel) (by decide +kernel),
    (sent.keeps 3 (by decide +kernel)).trans (gp.trans ((iter.kept 3 (by decide)).trans h.gp)),
    call.root.trans ((iter.kept 8 (by decide)).trans h.rootValue),v,call⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (ram : b.ram.Within machine.ram)
include hc image p ram

theorem first (called : Called s t) (h : Built img b t z a child word f inv)
    (root : t.regs.get 8 = Slot.va a 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DescriptorMap.Regions.returnPC
      (z.own cpu) firstRows KA.cursorMap
      iprop(∃ u : State, ⌜Mapping img b u a word inv⌝ ∗ u.own cpu) := by
  have before := copy (rsw := rsw) cpu hc image p ram called h root
  refine before.bind (own := fun q : State => q.own cpu) ?_
  intro q post
  have access := Tree.access cpu hc b rsw
  obtain ⟨v,path,done⟩ := Largest.run cpu hc image access post.ready
  have addr : jumpPc (q.regs.get 1) = Args.returnPC := by rw [post.ra]; decide +kernel
  rw [addr] at path
  have ready : Largest.Next.ReadyAt .kernel v cursorDepth KA.linked.physBase KA.kernelBase kernelLength :=
    ⟨done.stack,done.space,cursorRoom,done.iter,fits,by decide +kernel⟩
  obtain ⟨u,go,out⟩ := Largest.Next.runAt cpu hc image access ready
  apply (path.append go).consequence .rfl
  iintro Hu
  iexists u
  iframe Hu
  ipureintro
  exact post.request p done out

end M0.Runtime.Kspace.Table.Boot.KernelMap
