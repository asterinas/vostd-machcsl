import M0.Runtime.Kspace.Table.Boot.Segment
import M0.Runtime.Kspace.Table.Boot.Foreground
import M0.Runtime.Kspace.Table.Boot.Reserve
import M0.Runtime.Kspace.Table.Cached.Link
import M0.Runtime.Kspace.Table.Boot.OriginISA
import M0.Runtime.Kspace.Table.Loop.ISA

/-! The first successful block becomes one root and seven child tables.
Only the specialization of the loop fixes its start slot and stack frame. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Iris.BI Iris.ProofMode
variable {real : BootImage} {z : State}

def Writable (a : PAddr) := Bare.entryPC.toNat ≤ a.toNat ∧ a.toNat + 4096 ≤ linearLimit
instance (a : PAddr) : Decidable (Writable a) := by unfold Writable; infer_instance

def linked (a : PAddr) := Loop.fill (fun _ => 0) 256 (Cached.pending a)

structure Called (img : Image) (b : BootConfig) (s t : State) (a : PAddr) (x : BitVec 32) : Prop where
  trace : ∃ u v regs, SegmentRegs b regs ∧ Opened b s u a Next.tableSP x ∧ Root img b u a Next.tableSP x ∧
    Loop.Iteration b (callerRegs regs) v a depth 263 x 4 7 ∧
    Reserve b v.mem a (Refill.view b) ∧ Pages b v.mem [] (Refill.inputs b).total ∧ ReadOnly img v.mem ∧
    Loop.Requested b v t a depth 263 (linked a) 4
  archive : Cached.Archive b a (Refill.view b) (Cached.pending a).reverse [] t.mem
  cell : ∃ mask, DirectMap.PTE.Encode.ISA t.mem mask b.harts

theorem balance (receipt : Refill.Receipt b u) (hit : Refill.granted b) (src : Refill.Source img b z) :
    Cached.charge (Refill.freeAfter b) 7 = (Refill.inputs b).total := by
  have exactBytes := receipt.available src
  rw [ite_eq_left hit] at exactBytes
  change Refill.freeAfter b - (28672 : PAddr) = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change 28672 ≤ (Refill.freeAfter b).toNat; omega)]
  change (Refill.freeAfter b).toNat - 28672 = _
  omega

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Root.archive {y : Pool.Transfer.Pools.View} (h : Root img b t a sp x)
    (p : Plan b) (f : Slot.Frame b a) (away : Reserve.Away y a) (xs : List PAddr) :
    owns (GF := GF) t.mem ⊢ ⌜Cached.Archive b a y [] xs t.mem⌝ := by
  obtain ⟨_,word,_⟩ := h.lock
  iintro Hm
  ihave %spare := Segment.subword (GF := GF) (i := 2) h.data
    (Slot.fieldNat (i := 2) (f.paAligned p _ (by decide)) (by decide)) (by decide) $$ Hm
  ipureintro
  exact ⟨f,away,spare,⟨_,word⟩,fun _ h => by cases h⟩

def used (real : BootImage) (r : FreeRAM) (a : PAddr) : IProp GF :=
  iprop(block a 4096 (linked a) ∗ Cached.assets real (Cached.finish (Cached.initial r a 0)))

def seriesRows := (Enter.body ++ (Cached.code ++ Advance.rows)) ++ Loop.requestRows

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem series (elf : Next.ImageOK img) (ordinary : ¬ Refill.recursive b) (hit : Refill.granted b)
    (fund : Captured.Supply b (Mapping.remaining b) r)
    (src : Refill.Source img b z) (prior : Refill.Complete img b z s) (segment : CapturedSegment b s)
    (h : Client b s (Refill.block b) Next.tableSP x) (ro : ReadOnly img s.mem)
    (cell : ∃ mask, DirectMap.PTE.Encode.ISA s.mem mask b.harts)
    (region : Memset.Region b.ram (Refill.block b) 4096) (ok : Writable (Refill.block b))
    (out : Opened b s u (Refill.block b) Next.tableSP x) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Enter.loopPC
      iprop((u.own cpu ∗ block (Refill.block b) 4096 (fun _ => 0)) ∗
        real.pool (r.takeRange (Refill.block b) 4096).free) seriesRows Next.allocator
      iprop(∃ t : State, ⌜Called img b s t (Refill.block b) x⌝ ∗ t.own cpu ∗
        used real r (Refill.block b)) := by
  have init := root p (by rw [stack]; exact room.frame) h ro out
  have fr := foreground (img := img) (GF := GF) p h out
  have ready := cache p hit ordinary (x := x) (t := u) (by rw [← stack]; exact h)
    src prior room (by rw [← stack]; exact out)
  obtain ⟨reserve,away⟩ := Reserve.initial p cov src hit ordinary h
    (by rw [stack]; exact room.frame) prior out
  obtain ⟨mid,_,post⟩ := prior
  rw [Refill.Outcome,ite_eq_right ordinary] at post
  obtain ⟨v,y,returned,_,dispatch⟩ := post
  obtain ⟨_,_,regs,_,done⟩ := returned.trace
  have saved : Refill.Frames regs s.mem := by rw [dispatch.mem]; exact done.frames
  have seq := Cached.batch (y := Refill.view b) (GF := GF) (old := Refill.freeAfter b) p cov img real fund
    returned.receipt hit ok.1 ok.2
  let a := Refill.block b
  let provider := Cached.supply (GF := GF) (Refill.view b) img b a real
  let inv := Cached.initial r a (Refill.freeAfter b)
  have supply : Cached.Ready img b inv u.mem := by
    obtain ⟨mask,cell⟩ := cell
    refine ⟨?_,init.ro,mask,out.isa p h cell⟩
    simpa only [inv,Cached.initial,Cached.pending,List.reverse_reverse] using ready
  have calls : Loop.Calls provider cpu cfg b rsw a depth 4 :=
    Cached.calls cpu hc image p cov ram elf room (by decide +kernel)
  unfold seriesRows
  intro code safe
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨⟨Hr,Hm⟩,Hpage⟩,Hpool⟩,HΦ⟩
  ihave %start := fr regs saved region init $$ Hm
  ihave %archive := init.archive (GF := GF) (y := Refill.view b) p h.ready.frame
    reserve.separate (Cached.pending a) $$ Hm
  have first : Loop.Supplied provider b (callerRegs regs) a depth 256 x 4 0 inv u := by
    refine ⟨start,supply,reserve,archive,?_⟩
    simpa only [inv,Cached.initial,Cached.pending,List.mem_reverse] using away
  have run := Loop.continueToAllocator hc image p cov ram calls seq first (by decide)
    (by decide) (by rw [Cached.length]; decide) (fun valid => valid.1.ro) elf
  rw [show Loop.cursor 256 = Enter.loopPC by rfl] at run
  specialize run code safe
  dsimp only [provider,inv,a,Loop.rows,Binary.resumeAt,Loop.resources,Cached.supply,State.own,Cached.initial,
    Cached.assets,Cached.children] at run
  iapply run
  iframe Hw Hc Hclk Hp HT Hr Hm Hpage Hpool
  iintro Hc Hclk Hp HT ⟨%t,%proof,⟨Ht,Hroot⟩,Hrest⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  dsimp only [used,linked,Cached.assets,Cached.finish,Cached.initial]
  iframe Ht Hroot Hrest
  ipureintro
  obtain ⟨w,⟨iteration,last⟩,requested⟩ := proof
  rw [Cached.length] at iteration requested
  have archiveAt : Cached.Archive b a (Refill.view b) ((Cached.pending a).reverse ++ []) [] t.mem :=
    last.2.2.1.requested p requested
  rw [List.append_nil] at archiveAt
  obtain ⟨mask,kept⟩ := last.1.cell
  refine ⟨⟨u,w,regs,segment regs saved,out,init,iteration,last.2.1,?_,last.1.ro,requested⟩,archiveAt,
    mask,requested.isa kept⟩
  have pages := last.1.pages
  simp only [Cached.finish,List.reverse_nil,Cached.length,
    balance returned.receipt hit src] at pages
  exact pages

end M0.Runtime.Kspace.Table.Boot
