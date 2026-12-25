import M0.FrameMeta
import M0.Allocator.Cursor

/-! Relate the actual allocator fields to the residual physical pool at
the format call. The metadata size is a specification of the next
request. No allocator call or zeroing loop is assumed to have run. -/
namespace M0
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early
open Regions.Normalize M0.Rust

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Allocator

def initial : Cursor := ⟨chosen.start, dtb⟩
def decodeCursor (ys : Bytes) : Cursor := ⟨read ys 40 8, read ys 16 8⟩

theorem decoded (ys : Bytes) (h : selected ys = true) :
    decodeCursor ys = initial ∧ read ys 8 8 = initial.tail := by
  obtain ⟨_,hs,he,_,_,ht,_⟩ := fields ys h
  rw [decodeCursor,ht,he]
  exact ⟨rfl,hs⟩

theorem initial_free : Cursor.Valid Reset.afterFormat initial := by
  have h : Reset.afterFormat.allows initial.tail chosen.size.toNat = true := by decide +kernel
  have he : initial.tail.toNat + chosen.size.toNat = initial.limit.toNat := usable.2.2.2.1
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    usable.2.2.2.2.1, by decide +kernel, ?_⟩
  intro p hlo hhi
  exact Reset.afterFormat.sound h p hlo (he.symm ▸ hhi)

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

theorem sizing (xs : Bytes) (h : stackFacts xs) :
    frames xs = 32768 ∧ metaPages xs = 512 ∧ frames xs * 64 < 2^64 := by
  unfold metaPages frames
  rw [h.2.1, h.2.2.1]
  decide +kernel

theorem fits (xs ys : Bytes) (hx : stackFacts xs) (hy : selected ys = true) :
    (decodeCursor ys).Fits (read ys 40 8) (metaPages xs * 4096) := by
  change (decodeCursor ys).Fits (decodeCursor ys).tail _
  rw [(decoded ys hy).1, (sizing xs hx).2.1]
  unfold Cursor.Fits
  decide +kernel

def requiredBytes : Nat := 512 * 4096

theorem fits_initial : initial.Fits initial.tail requiredBytes := by
  unfold Cursor.Fits
  decide +kernel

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
