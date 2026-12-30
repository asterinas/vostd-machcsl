import M0.Runtime.Kspace.Table.Boot.Linear.Hit
import M0.Runtime.Kspace.Table.Cached.Proof
import M0.Runtime.Kspace.Table.AllocEntry.Return

/-! A successful allocation through a noncontiguous entry. Both lower
levels use the same call frame. The parent, descriptor reference, index,
level, child count and returned frame are independent parameters. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open AllocEntry.Success (Packed)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {c v t z : State} {root ref child old : PAddr}
    {img : Image} {l : BitVec 8} {n : BitVec 16} {i : Nat} {xs : List PAddr}

def dispatched (img : Image) (c : State) (root ref : PAddr) (l : BitVec 8) :=
  AllocEntry.forwarded img (AllocEntry.tested c callDepth root l 0 entrySP ref)

def encodeRows := AllocEntry.Success.prefixRows ++ AllocEntry.EncodeChild.rows

theorem callbackEncode [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {P Q : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (input : AllocEntry.Claimed.Input b v child callDepth l)
    (region : Memset.Region b.ram child 4096) (g : Bytes)
    (take : P ⊢ block child 4096 g ∗ Q) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocReturn
      iprop(v.own cpu ∗ P) encodeRows AllocEntry.reprReturn
      iprop(∃ t : State, ⌜Packed b v t child callDepth l⌝ ∗
        t.own cpu ∗ block child 4096 (fun _ => 0) ∗ Q) := by
  have start := AllocEntry.Success.startFromRequest (rsw := rsw) cpu hc image p cov ram input region g
  refine Binary.path.bind (post := fun w => AllocEntry.Success.Fresh b v w child callDepth l)
    (own := fun w => iprop(w.own cpu ∗ block child 4096 (fun _ => 0) ∗ Q))
    (b := AllocEntry.lockReturn) (xs := AllocEntry.Success.prefixRows)
    (ys := AllocEntry.EncodeChild.rows) ?_ ?_
  · apply (start.frame Q).consequence
    · iintro ⟨Hv,HP⟩
      icases take $$ HP with ⟨Hchild,HQ⟩
      iframe Hv Hchild HQ
    iintro ⟨⟨%w,%held,Hw,Hchild⟩,HQ⟩
    iexists w
    iframe Hw Hchild HQ
    ipureintro
    exact held
  intro w held
  have encode := AllocEntry.Success.pointerFromRequest (rsw := rsw) cpu hc image p cov ram
    input region.mapped (by decide +kernel) held
  apply (encode.frame iprop(block child 4096 (fun _ => 0) ∗ Q)).consequence .rfl
  iintro ⟨⟨%t,%packed,Ht⟩,Hchild,HQ⟩
  iexists t
  iframe Ht Hchild HQ
  ipureintro
  exact packed

theorem callbackKeep (p : Plan b)
    (served : Served b (dispatched img c root ref l) v callDepth xs child old l)
    (packed : Packed b v t child callDepth l) (parent : Slot.Frame b root) (diff : child ≠ root) :
    AllocEntry.Success.Preserved b root callDepth (dispatched img c root ref l).mem t.mem :=
  (served.preserved p parent cacheRoom.lower).trans
    (packed.preservedFromRequest p parent served.input.frame diff callRoom (by decide +kernel))

theorem callbackInput
    (served : Served b (dispatched img c root ref l) v callDepth xs child old l)
    (packed : Packed b v t child callDepth l)
    (keep : AllocEntry.Success.Preserved b root callDepth (dispatched img c root ref l).mem t.mem)
    (parent : Slot.Frame b root) (region : Memset.Region b.ram root 4096)
    (count : Report.Word t.mem (Slot.pa b root 0) 2 n)
    (desc : PadIntegral.Read imageBank (AllocEntry.pushed c callDepth).mem ref 8 (Slot.va root 0))
    (index : PadIntegral.Read imageBank c.mem (entrySP+16) 8 (Table.Enter.ord i))
    (space : Walk.StackSpace c.mem) (bound : i < 512)
    (lo : (physical entrySP).toNat + 24 ≤ (physical ref).toNat)
    (hi : (physical ref).toNat + 8 ≤ initStackPA.toNat + initStackSize) :
    AllocEntry.Install.InputAt b t root entrySP ref i (Encode.encoded child 0) n := by
  obtain ⟨_,fresh,enc⟩ := packed.trace
  obtain ⟨_,_,_,locked,_⟩ := fresh.trace
  have spills := callRoom.writes c
  have copy := callRoom.frame.parent
  have position := spills.keep index.2 (by decide +kernel)
  refine ⟨(packed.keeps 8 (by decide)).trans (served.post.kept 8 (by decide)),
    enc.encoded,(packed.keeps 20 (by decide)).trans (served.post.kept 20 (by decide)),
    (enc.keeps 23 (by decide)).trans locked.bias,
    ⟨desc.1,keep.keep desc.2 (.inl ⟨Nat.le_trans (by decide +kernel) lo,hi⟩)⟩,
    ⟨index.1,keep.keep position (.inl (by decide +kernel))⟩,
    count,parent,region,copy.1,keep.has (spills.has (space copy.2)),?_,bound⟩
  exact .inl (Nat.le_trans (by decide +kernel) lo)

end M0.Runtime.Kspace.Table.Boot.Linear
