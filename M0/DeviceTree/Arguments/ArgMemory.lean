import M0.DeviceTree.Arguments.Arguments
import M0.Runtime.Metadata.Prefix

/-! The search changes only the initial stack span. Obtain the caller's
save slots, the global descriptor, the once flags and the offset cell
directly from the boot memory. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 500000
set_option maxRecDepth 16384

namespace Args
open M0.Rust.PostFdt Geometry Report View

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (img : Image)

def seed (pa : PAddr) := Reset.landAt 0 pa bootSeed

def body :=
  let f := seed pa
  let q := Rust.Fdt.returnRegs (Rust.fdtRegsAt pa (firstRegs f)) (Dtb.byte dt)
  i.tailBody img (f .x1) (Input.atChosen pa dt f) q

def rest := (body i img).drop 2

def memory (st : Bytes) := Node.Cpus.memory st (Node.blob pa dt :: rest i img)

theorem published : Node.PublishedFrom pa dt (rest i img) img :=
  ⟨(rest i img).drop 2,rfl⟩

theorem sep (h : Geometry.Suitable i.config allowHigh) (st : Bytes) :
    View.separated (memory i img st) := by
  have eq : (memory i img st).map View.area =
      (body i img).map View.area := by
    change List.map View.area (Span.mk initStackPA initStackSize st :: _) =
      List.map View.area (Span.mk initStackPA initStackSize _ :: _)
    rw [List.map_cons,List.map_cons]
    rfl
  unfold View.separated
  rw [eq]
  exact i.separatedBody img _ _ _ (i.plan h).end_le

theorem span {st : Bytes} (s : Span) (h : s ∈ memory i img st) :
    View.hasSpan (memory i img st) s := ⟨s,h,Subspan.refl s⟩

theorem onceByte (h : Geometry.Suitable i.config allowHigh) (st : Bytes) :
    Word (memory i img st) oncePA 1 2 := by
  refine (View.field (sep i img h st)
    (span i img ⟨oncePA,8,nthByte (n := 8) 2⟩ (List.mem_of_getElem? (i := 5) rfl)) (by decide +kernel)).mpr ?_
  kernel_rfl

structure Source (m : Memory) (pa : PAddr) (dt : File) : Prop where
  lo : View.available m Buffers.deep
  hi : View.available m Geometry.Normalize.high
  dest : View.available m ⟨Report.info.toNat,Copy.infoSize⟩
  saved : Release.Source m
  flag : Word m oncePA 4 2
  record : Word m (globalPA+16) 8 (Input.record pa dt 2)
  loaded : Word m CollectStart.offsetPA 8 KA.linked.offset

omit platform in
private theorem wordArray {m : Memory} (sm : View.separated m)
    {b a : PAddr} {n : Nat} {f : WordArray}
    (sp : View.hasSpan m ⟨b,n,Input.Tail.fromWords f⟩) (j : Nat)
    (hit : (Span.mk b n (fun _ => 0)).covers a 8 = true)
    (pos : a.toNat - b.toNat = 8*j) :
    Word m a 8 (f j) := by
  rw [View.field sm sp hit]
  simp only [Span.read,Span.offset,pos]
  apply Allocation.read_word
  intro k hk
  rw [Input.Tail.fromWords,show (8*j+k)/8 = j by omega,show (8*j+k)%8 = k by omega]

omit platform in
private theorem buildSource (m : Memory) (dt : File) (pa : PAddr) (q : RegMap)
    (sm : View.separated m)
    (lo : View.available m Buffers.deep)
    (hi : View.available m Geometry.Normalize.high)
    (dest : View.available m ⟨Report.info.toNat,Copy.infoSize⟩)
    (area : View.available m ⟨savePA.toNat,72⟩)
    (outerArea : View.available m ⟨Publish.outerPA.toNat,16⟩)
    (early : View.hasSpan m ⟨earlyPA,4,nthByte (n := 4) 1⟩)
    (save : View.hasSpan m ⟨savePA,72,Input.Tail.fromWords (Rust.PostFdt.saved q)⟩)
    (caller : View.hasSpan m ⟨savePA+72,16,Input.Tail.fromWords (outer q)⟩)
    (once : View.hasSpan m ⟨oncePA,8,nthByte (n := 8) 2⟩)
    (global : View.hasSpan m ⟨globalPA,56,Input.Tail.fromWords (Input.record pa dt)⟩)
    (off : View.hasSpan m ⟨KA.highPA KA.loadedOffset,8,nthByte (n := 8) 0xffffffff00000000⟩) :
    Source m pa dt := by
  refine ⟨lo,hi,dest,⟨area,outerArea,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [View.field sm early (by decide +kernel)]; decide +kernel
  · exact wordArray sm save 8 (a := Return.slot savePA 64) (by decide +kernel) (by decide +kernel)
  · exact wordArray sm save 7 (a := Return.slot savePA 56) (by decide +kernel) (by decide +kernel)
  · exact wordArray sm caller 1 (a := Return.slot Publish.outerPA 8) (by decide +kernel) (by decide +kernel)
  · rw [View.field sm once (by decide +kernel)]; decide +kernel
  · exact wordArray sm global 2 (a := globalPA+16) (by decide +kernel) (by decide +kernel)
  rw [View.field sm off (by decide +kernel)]; decide +kernel

theorem source (h : Geometry.Suitable i.config allowHigh) (st : Bytes) :
    Source (memory i img st) pa dt := by
  let f := seed pa
  let q := Rust.Fdt.returnRegs (Rust.fdtRegsAt pa (firstRegs f)) (Dtb.byte dt)
  refine buildSource _ _ _ q (sep i img h st) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨⟨Input.Tail.deepPA.toNat,Input.Tail.deepSize⟩,List.mem_of_getElem? (i := 4) rfl,
      by unfold Buffers.deep Interval.inside; decide +kernel⟩
  · exact ⟨⟨initStackPA.toNat,initStackSize⟩,List.mem_cons_self,
      by unfold Geometry.Normalize.high Interval.inside; decide +kernel⟩
  · exact ⟨⟨(oncePA+8).toNat,Input.Tail.afterOnce⟩,List.mem_of_getElem? (i := 6) rfl,
      by unfold Interval.inside; decide +kernel⟩
  · exact ⟨⟨savePA.toNat,72⟩,List.mem_of_getElem? (i := 14) rfl,by unfold Interval.inside; decide +kernel⟩
  · exact ⟨⟨(savePA+72).toNat,16⟩,List.mem_of_getElem? (i := 15) rfl,by unfold Interval.inside; decide +kernel⟩
  · exact span i img _ (List.mem_of_getElem? (i := 7) rfl)
  · exact span i img _ (List.mem_of_getElem? (i := 14) rfl)
  · exact span i img _ (List.mem_of_getElem? (i := 15) rfl)
  · exact span i img _ (List.mem_of_getElem? (i := 5) rfl)
  · exact span i img _ (List.mem_of_getElem? (i := 3) rfl)
  · exact span i img _ (List.mem_of_getElem? (i := 13) rfl)

end Args

end M0.Runtime.Reloc
