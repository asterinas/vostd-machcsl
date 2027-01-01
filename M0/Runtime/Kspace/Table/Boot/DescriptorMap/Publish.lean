import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Supply
import M0.Runtime.Kspace.Table.Cursor.New.Publish

/-! Recover the caller's registers from the descriptor request, then
publish the cursor object and return to the actual second call site. -/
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

theorem Probed.caller (h : Probed img b s t r a x word) (p : Plan b)
    (small : Cursor.wide b.limit = false) :
    ∃ q, Complete img b s q r a x word ∧ q.regs.get 2 = Stack.addr cursorDepth ∧
      q.regs.get 1 = DirectMap.Next.returnPC ∧
      Callee.Frame.Saved sizeBytes (sp cursorDepth) q.regs t.mem := by
  obtain ⟨z,pre,out⟩ := h.trace
  obtain ⟨w,child,first,_,_,_,rfl⟩ := pre.trace
  obtain ⟨q,done,enter⟩ := first.trace
  obtain ⟨_,call,_⟩ := done.next p small
  obtain ⟨_,setup,_⟩ := call.setup
  rw [out.mem]
  exact ⟨q,done,setup.stack,setup.ra,enter.saved⟩

structure Published (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word child : PAddr) (g : Pack.Guard) (inv : Cached.Inventory) : Prop where
  trace : ∃ u v q, Complete img b s q r a x word ∧
    Pack.PostAt u v child cursorDepth DirectMap.Next.location (descriptorEnd b) g ∧
    Return.PostAt v z q.regs cursorDepth DirectMap.Next.location (descriptorStart b)
      (descriptorEnd b) g.level
  gp : z.regs.get 3 = KA.cpuLocal
  supply : Supply img b z.mem a child word g inv

theorem published {q : State} (p : Plan b)
    (done : Complete img b s q r a x word) (gp : u.regs.get 3 = KA.cpuLocal)
    (supply : Supply img b u.mem a child word g inv)
    (pack : Pack.PostAt u v child cursorDepth DirectMap.Next.location (descriptorEnd b) g)
    (out : Return.PostAt v z q.regs cursorDepth DirectMap.Next.location (descriptorStart b)
      (descriptorEnd b) g.level) :
    Published img b s z r a x word child g inv :=
  ⟨⟨u,v,q,done,pack,out⟩,out.gp.trans ((pack.keeps 3 (by decide)).trans gp),
    (supply.stack p pack.writes (by decide +kernel)).stack p out.writes (by decide +kernel)⟩

theorem Published.object (h : Published img b s z r a x word child g inv) :
    Return.ObjectAt z.mem child cursorDepth DirectMap.Next.location (descriptorStart b)
      (descriptorEnd b) g := by
  obtain ⟨_,_,_,_,pack,out⟩ := h.trace
  exact out.objectAt pack

def publishRows := scanRows ++ Cursor.New.publishRows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem publish (small : Cursor.wide b.limit = false) (h : Probed img b s t r a x word)
    (stop : lower b = false) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (lockPC b)
      iprop(t.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0)) publishRows DirectMap.Next.returnPC
      iprop(z.own cpu ∗ block (t.regs.get 9) 4096 (fun _ => 0)) ∧
      Published img b s z r a x word (t.regs.get 9) (Pack.directGuard b.limit) (reserve b r a) := by
  obtain ⟨q,done,stack,ra,saved⟩ := h.caller p small
  obtain ⟨y,ready⟩ := h.prepare p small h.page.1
  obtain ⟨v,path,scanned⟩ := scan (rsw := rsw) cpu hc image p cov ram small ready h.page.2.2
  obtain ⟨u,lock,restored,_⟩ := scanned.trace
  obtain ⟨z,ret,w,pack,out⟩ := Cursor.New.publishAt cpu hc image (Tree.access cpu hc b rsw)
    p ready lock restored stack saved
  have address : jumpPc (q.regs.get 1) = DirectMap.Next.returnPC := by
    rw [ra]
    decide +kernel
  rw [address] at ret
  rw [lockPC,stop]
  have gp := restored.gp.trans (lock.gp.trans (h.resources p cov small).2.1)
  exact ⟨z,path.append (ret.frame _),published p done gp (scanned.supply p cov small h) pack out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
