import M0.Certificates.Family.Queries.FindNext.Opening.BeforeRoot.Retry.Result

/-! Lift the sparse root-name execution through the caller's live slots.
The observation from the first matched node supplies these values at
nodeFind[38]. The next caller receives them after any pre-root NOP run. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word)
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
local instance retryFrameWindow : Stack.Window := .whole

namespace Retry
variable {img : Image} {dt : File} {mask : Mask} {j : Nat} {a : SiteInfo} {s t : Model}
  {shelf : Success.Shelf} {p : Pattern.Params}

private theorem preserveSlots {before : Cells}
    (pre : Success.Available shelf a p before) :
    frameCells shelf p ⊆ before := by
  intro c mem
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
  exact member (pre q m).2.2.known

private theorem preserved (pre : Success.Available shelf a p s.cells)
    (h : frameCells shelf p ⊆ t.cells) (sep : Separate t.cells) :
    Success.Available shelf a p t.cells := by
  intro q mem
  obtain ⟨f,b,legal,stack,_⟩ := pre q mem
  exact ⟨f,b,legal,stack,sep.lookupOf (by decide) (h (List.mem_map.mpr ⟨q,mem,rfl⟩))⟩

private theorem grow {n l : Nat} {total used : PAddr}
    (pre : Padding.Entry s a n l total used) (ext : Extends s t) :
    Padding.Entry t a n l total used := by
  have get {i : Reg} {v : Value} (ok : s.regs.get i = v) : t.regs.get i = v := by
    rw [ext.regs,ok]
  exact ⟨⟨get pre.stack,get pre.result,get pre.cursor,get pre.device,get pre.path,get pre.width,
    get pre.remains,ext.slot pre.pos.ptr,ext.slot pre.pos.left⟩,ext.slot pre.pointer,
    get pre.widthReg,get pre.totalReg,get pre.beforeReg,pre.size⟩

private theorem trim {cs : Cells} (h : Extends {s with cells := s.cells ++ cs} t) : Extends s t :=
  ⟨h.regs,fun _ m => h.sub (List.mem_append_left _ m),h.sep⟩

theorem scan
    (front : FrameAt s Success.initrd)
    (cur : SkipEnter.Position s.cells Success.initrd.cursor (Fdt.word dt 8) (Fdt.word dt 36))
    (pads : Padding.Pads dt mask (Fdt.word dt 8) j)
    (tag : Word dt mask j 1) (name : SkipReturn.Label dt mask j (Opening.limit dt) [])
    (room : j+12 ≤ Opening.limit dt) (inside : Opening.limit dt ≤ dt.size)
    (small : dt.size < 2^32) (sep : Separate s.cells)
    (slots : Success.Available shelf Success.initrd p s.cells)
    (clear : covers (Reloc.Args.data img dt) Success.initrd shelf p = true) :
    ∃ n t total used, Family.run mask (Reloc.Args.data img dt) setup s n = some (Padding.enter,t) ∧
      Padding.Entry t Success.initrd (j+8) (Opening.limit dt) total used ∧
      Success.Available shelf Success.initrd p t.cells := by
  let d := Reloc.Args.data img dt
  have src : Source d dt := ⟨rfl,rfl,by omega⟩
  rw [show Fdt.word dt 36 = Opening.limit dt - Fdt.word dt 8 from
    (Nat.add_sub_cancel_left _ _).symm] at cur
  obtain ⟨n,t,scan,live,same⟩ := startScan src front.cur cur pads (by omega) (by omega) tag
  have input := front.pass same
  let i : Input := ⟨img,dt,mask,t.regs,j⟩
  have valid : i.Valid := ⟨pads.bound,room,inside,small,name⟩
  let extra := frameCells shelf p
  have allow : Frame.Allows d (protect d Success.initrd) := fun _ ok => (Bool.and_eq_true_iff.mp ok).1
  have safe : Frame.covers (protect d Success.initrd) i.retryEntry.cells i.retryLast.cells extra = true := by
    refine List.all_eq_true.mpr ?_
    intro c mem
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear c mem)
    exact Bool.and_eq_true_iff.mpr ⟨one,Bool.or_eq_true_iff.mpr (.inl two)⟩
  have sameCells : t.cells = s.cells := same.1
  have large : Extends {i.retryEntry with cells := i.retryEntry.cells ++ extra} t := by
    refine ⟨input.normal live,List.append_subset.mpr ⟨input.params,?_⟩,by rw [sameCells];exact sep⟩
    rw [sameCells]
    exact preserveSlots slots
  have proposed := Frame.extend allow safe valid.retryMatched
  obtain ⟨u,body,ext⟩ := large.run proposed
  have subset := trim (s:=i.retryLast) (t:=u) (cs:=extra.filter (Frame.outside (protect d Success.initrd))) ext
  have carry : extra ⊆ u.cells := by
    intro c mem
    have free := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp clear c mem)).2
    exact ext.sub (List.mem_append_right _ (List.mem_filter.mpr ⟨mem,free⟩))
  exact ⟨_,u,i.total,i.used,Input.thenRun scan body,grow valid.retryLive subset,preserved slots carry ext.sep⟩

end Retry

end M0.Runtime.Reloc.Family.Queries.FindNext.RootFields.BeforeRoot
