import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Entry

/-! The requested page fits underneath every guard the descriptor
walk can produce. In particular an installed level-one node can only
be selected when the requested interval is smaller than 2 MiB. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {r : FreeRAM} {parent : PAddr}
    {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open FrameMeta

theorem liveFloor (p : Plan b) (small : Cursor.wide b.limit = false) :
    descriptorLevel b ≤ (livePage b).tag := by
  unfold livePage
  by_cases more : lower b = true
  · rw [ite_eq_left more]
    by_cases go : Allocate.deeper b = true
    · have order : descriptorLevel b = 1 := (of_decide_eq_true go).1
      rw [ite_eq_left go,order]
      decide +kernel
    have narrow : ¬ 2^30 ≤ bytesFor b.ram := by
      intro big
      rw [lower,Cursor.Child.descend,stopAtChild,decide_eq_true big] at more
      contradiction
    rw [ite_eq_right go,descriptorOrder p small,ite_eq_right narrow]
    split <;> decide +kernel
  rw [ite_eq_right more,descriptorOrder p small]
  split
  · decide +kernel
  split <;> decide +kernel

theorem pageBound (p : Plan b) (small : Cursor.wide b.limit = false)
    (l : DirectMap.Page) (bound : l.width ≤ (length b).toNat) :
    l.tag ≤ descriptorLevel b := by
  have high : (length b).toNat ≤ 2^33 := (descriptorRange p small).2.2.1
  have size : (length b).toNat = bytesFor b.ram := (Descriptor.sizes p.valid).2.2.2.1
  rw [descriptorOrder p small]
  cases l with
  | base =>
    split
    · decide +kernel
    split <;> decide +kernel
  | large l =>
    cases l with
    | second =>
      change 2^21 ≤ _ at bound
      rw [ite_eq_left (by omega : 2^21 ≤ bytesFor b.ram)]
      split <;> decide +kernel
    | third =>
      change 2^30 ≤ _ at bound
      rw [ite_eq_left (by omega : 2^30 ≤ bytesFor b.ram)]
      decide +kernel
    | fourth =>
      change 2^39 ≤ _ at bound
      omega

theorem widthFits (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    (width b).Fits (base b) (descriptorStart b) (length b) :=
  DirectMap.largest_fits (fits p small region).1

theorem widthBound (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b) :
    (width b).tag ≤ (livePage b).tag :=
  BitVec.le_trans (pageBound p small _ (DirectMap.Page.fits_iff.mp (widthFits p small region)).1)
    (liveFloor p small)

theorem virtualLength (b : BootConfig) :
    descriptorEnd b - descriptorStart b = length b := by
  rw [descriptorEnd,BitVec.add_comm,BitVec.add_sub_cancel]

theorem Mapping.input (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (h : Mapping img b s t r a x word parent) :
    DirectMap.Enter.CursorInput t cursorDepth (base b) (descriptorStart b) (descriptorEnd b)
      (width b) (livePage b) (livePage b) := by
  obtain ⟨_,call⟩ := h.request.call
  obtain ⟨_,_,sent,_⟩ := call.trace
  have obj := h.request.object
  refine ⟨cursorRoom,by decide +kernel,sent.space,sent.stack,sent.cursor,sent.arg,
    ⟨sent.present,sent.level,sent.flags,sent.kind,sent.address⟩,
    ⟨obj.start,obj.stop,by rw [liveLevel small]; exact obj.level,
      by rw [liveLevel small]; exact obj.current⟩,
    BitVec.ult_iff_toNat_lt.mpr (interval p small).2.1,?_,widthBound p small region⟩
  rw [virtualLength]
  exact widthFits p small region

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
