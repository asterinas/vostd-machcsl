import M0.Memory.FrameMeta.Sizing
import M0.Memory.FrameMeta
import M0.Memory.Allocator.Cursor

/-! Relate the actual allocator fields to the residual physical pool at
the format call. The metadata size is a specification of the next
request. No allocator call or zeroing loop is assumed to have run. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early
open Regions.Normalize M0.Rust

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Allocator

def initialFor (l : RegionLayout) : Cursor := ⟨l.main.start, BitVec.ofNat 64 l.dtbStart⟩
def initial := initialFor linkedRegions
def decodeCursor (ys : Bytes) : Cursor := ⟨read ys 40 8, read ys 16 8⟩

theorem decodedFor {l : RegionLayout} (ys : Bytes) (h : selected ys l = true) :
    decodeCursor ys = initialFor l ∧ read ys 8 8 = (initialFor l).tail := by
  obtain ⟨_,hs,he,_,_,ht,_⟩ := fields ys h
  rw [decodeCursor,ht,he]
  exact ⟨rfl,hs⟩

theorem decoded (ys : Bytes) (h : selected ys = true) :
    decodeCursor ys = initial ∧ read ys 8 8 = initial.tail := decodedFor ys h

theorem initialFor_valid {l : RegionLayout} {r : FreeRAM} (hv : l.Valid)
    (hf : r.allows l.main.start l.main.size.toNat = true) :
    Cursor.Valid r (initialFor l) l.ram := by
  have hd : (initialFor l).limit.toNat = l.dtbStart := by
    exact Nat.mod_eq_of_lt (Nat.lt_trans hv.blob (Nat.lt_trans hv.after hv.top))
  have hb := (hv.usable _ l.main_mem rfl).1
  refine Cursor.Valid.ofRange hb (hv.mainSize.2.2.trans hd.symm) ?_ ?_ hf
  · change l.main.start.toNat % 4096 = 0
    rw [hv.mainSize.1, hv.kernelPage]
  · rw [hd, hv.dtbPage]

theorem initial_free : Cursor.Valid Reset.afterFormat initial := by
  have h : Reset.afterFormat.allows initial.tail chosen.size.toNat = true := by decide +kernel
  exact (initialFor_valid (r := Reset.afterFormat) linked_valid h).widen bootConfig_supported.bank

theorem decoded_free (ys : Bytes) (h : selected ys = true) :
    Cursor.Valid Reset.afterFormat (decodeCursor ys) := by
  rw [(decoded ys h).1]
  exact initial_free

end Allocator

namespace FrameMeta
open Allocator

def frames (xs : Bytes) :=
  ((read xs 0x2f78 8).toNat - (read xs 0x2f80 8).toNat) / 4096

def metaPages (xs : Bytes) := (frames xs * 64 + 4095) / 4096

theorem sizingFor {b : BootConfig} {xs : Bytes} (hb : b.Valid) (h : stackFacts xs b) :
    frames xs = frameCount b.ram ∧ metaPages xs = pageCount b.ram ∧
      frames xs * 64 + 4095 < 2^64 := by
  have hf : frames xs = frameCount b.ram := by
    rw [frames, h.2.1, h.2.2.1]
    exact spanFrames hb
  rw [metaPages, hf]
  exact ⟨rfl,rfl,(countBounds hb).2.2.2⟩

theorem sizing (xs : Bytes) (h : stackFacts xs) :
    frames xs = 32768 ∧ metaPages xs = 512 ∧ frames xs * 64 < 2^64 := by
  obtain ⟨hf,hp,hn⟩ := sizingFor bootConfig_supported.valid h
  exact ⟨hf,hp,by omega⟩

def requiredBytes := bytesFor bootConfig.ram

theorem fitsFor {b : BootConfig} {r : FreeRAM} {ys xs : Bytes}
    (hb : b.Valid) (hv : (layoutFor b).Valid) (hg : fitsGap (layoutFor b))
    (hf : r.allows (layoutFor b).main.start (layoutFor b).main.size.toNat = true)
    (hx : stackFacts xs b) (hy : selected ys (layoutFor b) = true) :
    (decodeCursor ys).Fits (read ys 40 8) (metaPages xs * 4096) := by
  change (decodeCursor ys).Fits (decodeCursor ys).tail _
  rw [(decodedFor ys hy).1, (sizingFor hb hx).2.1]
  have hd : (initialFor (layoutFor b)).limit.toNat = (layoutFor b).dtbStart :=
    Nat.mod_eq_of_lt (Nat.lt_trans hv.blob (Nat.lt_trans hv.after hv.top))
  apply (initialFor_valid (r := r) hv hf).fitsPages (countBounds hb).1
  rw [hd]
  exact (hg.inside hv).2

theorem fits_initial : initial.Fits initial.tail requiredBytes := by
  have hg : fitsGap linkedRegions := by decide +kernel
  exact initial_free.fitsPages (countBounds bootConfig_supported.valid).1
    (hg.inside linked_valid).2

theorem fits (xs ys : Bytes) (hx : stackFacts xs) (hy : selected ys = true) :
    (decodeCursor ys).Fits (read ys 40 8) (metaPages xs * 4096) :=
  fitsFor (r := Reset.afterFormat) bootConfig_supported.valid linked_valid (by decide +kernel)
    (by decide +kernel) hx hy

theorem residual : Cursor.Valid (Reset.afterFormat.takeRange initial.tail requiredBytes)
    (initial.advance initial.tail requiredBytes) :=
  initial_free.advance fits_initial

end FrameMeta

namespace Reset
open Allocator FrameMeta

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Turn a fitting request into exclusive ownership for a continuation.
This only changes the separation of resources at the same PC. -/
theorem stage.pages {img : Image} {data : Fdt.Header} {σ : MState}
    {r : FreeRAM} {rows : Switch.Code} {pc : Addr} {P F : IProp GF}
    (prev : stage img data σ r rows pc P F) {cur : Cursor} {a : PAddr} {n : Nat}
    (hr : Cursor.Valid r cur) (hf : cur.Fits a n) :
    stage img data σ (r.takeRange a n) rows pc P
      iprop(block a n (fun j => (boot img data).byte (a.toNat + j)) ∗ F) := by
  have h := hr.take (GF := GF) hf (boot img data)
  unfold stage resumeAt stageState at prev ⊢
  iintro ⟨Hm,Hr,Ht,HΦ⟩
  iapply prev
  iframe Hm Hr Ht
  iintro Hc Hclk Hp HT ⟨HP,Hw,⟨Hd,Hpool⟩,HF⟩
  icases h $$ Hpool with ⟨Ha,Hpool⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iframe HP Hw Hd Hpool Ha HF

def withMetaPages (img : Image) (data : Fdt.Header) (σ : MState) : Prop :=
  stage img data σ (afterFormat.takeRange initial.tail requiredBytes) formatRows KA.fmtWrite
    (atFmt (GF := GF) hart (roBytes img) (fun i => data (40 + i)))
    iprop(block initial.tail requiredBytes (fun j => (boot img data).byte (initial.tail.toNat + j)) ∗
      formatFrame data (σ.regs hart))

theorem formatPrefix.pages {img : Image} {data : Fdt.Header} {σ : MState}
    (h : formatPrefix (GF := GF) img data σ) : withMetaPages (GF := GF) img data σ := by
  unfold formatPrefix at h
  exact h.pages initial_free fits_initial

end Reset
end M0
