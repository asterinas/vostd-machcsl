import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Image

/-! The installed image supports fetches and data accesses through a
shared translation resource. This includes the two distinct pages used
to return from activate_kernel_page_table. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DescriptorMap KernelResume

set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {real : BootImage} {rsw : Nat → BitVec 2}

variable [BootWindow] {cfg : MConf}

theorem imageAccess (writes : Bool) (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (kind : BootFetch.Operation) (va : PAddr)
    (advance : ∀ d δ, dirtyAllowed writes d δ →
      dirtyAllowed writes d (SupervisorLeaf.dirty δ kind.access))
    (range : KernelFields.containsVA va) :
    transSpecA cpu (finalConfig b a cfg) (imageToken (GF := GF) writes b real r a word parent cpu rsw)
      va kind.access (phys va) := by
  obtain ⟨can,inside,target⟩ := imageAddress va range
  rw [finalConfig,ite_eq_left yes,← target]
  have ok := (KernelResume.Switch.configured hc (Tree.ppn a)).hok
  have frames := h.frames yes small
  let path := permanent b r a
  let d := Tree.ad word
  have rule := BootFetch.access kind cpu (KernelResume.Switch.installed cfg (Tree.ppn a)) .sv48
    path ok va can (frames.valid ram _) (imagePage (PagingMode.sv48.vpnOf va)) d (dirtyAllowed writes d)
    (imageResident path d writes) (advance d) (fun _ t => BootFetch.Resident.mixed t (fun _ known => known.2))
    (fun _ t _ hd => BootFetch.Resident.filled t ⟨inside,rfl⟩ hd)
  intro Φ
  unfold imageToken
  iintro ⟨Hc,⟨HP,HR⟩,HΦ⟩
  have focus := frames.focus (GF := GF) cpu (Tree.ad word) writes inside
  unfold borrowed at focus
  icases focus $$ HP with ⟨HT,Hclose⟩
  unfold path d at rule
  iapply rule Φ
  iframe Hc HT
  iintro Hc HT
  iapply HΦ $$ Hc [HT Hclose HR]
  ihave HP := Hclose $$ HT
  iframe HP HR

theorem imageFetch (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (va : PAddr)
    (range : KernelFields.containsVA va) :
    transSpecX cpu (finalConfig b a cfg) (fresh (GF := GF) b real r a word parent cpu rsw)
      va (phys va) :=
  imageAccess false cpu hc ram h yes small .instr va (fun _ _ h => h) range

theorem imageLoad (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (va : PAddr)
    (range : KernelFields.containsVA va) :
    transSpecA cpu (finalConfig b a cfg) (fresh (GF := GF) b real r a word parent cpu rsw)
      va (.Load .Data) (phys va) :=
  imageAccess false cpu hc ram h yes small .load va (fun _ _ h => h) range

theorem writeFetch (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (va : PAddr)
    (range : KernelFields.containsVA va) :
    transSpecX cpu (finalConfig b a cfg) (writable (GF := GF) b real r a word parent cpu rsw)
      va (phys va) :=
  imageAccess true cpu hc ram h yes small .instr va (fun _ _ h => h) range

theorem writeLoad (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (va : PAddr)
    (range : KernelFields.containsVA va) :
    transSpecA cpu (finalConfig b a cfg) (writable (GF := GF) b real r a word parent cpu rsw)
      va (.Load .Data) (phys va) :=
  imageAccess true cpu hc ram h yes small .load va (fun _ _ h => h) range

theorem imageStore (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (va : PAddr)
    (range : KernelFields.containsVA va) :
    transSpecA cpu (finalConfig b a cfg) (writable (GF := GF) b real r a word parent cpu rsw)
      va (.Store .Data) (phys va) :=
  imageAccess true cpu hc ram h yes small .store va (fun _ _ _ => .inr ⟨rfl,rfl⟩) range

theorem imageAtomic (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (va : PAddr)
    (range : KernelFields.containsVA va) :
    transSpecA cpu (finalConfig b a cfg) (writable (GF := GF) b real r a word parent cpu rsw)
      va (.Atomic (.AMOSWAP,true,false,.Data,.Data)) (phys va) :=
  imageAccess true cpu hc ram h yes small .atomic va (fun _ _ _ => .inr ⟨rfl,rfl⟩) range

theorem freshFetch (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) (va : PAddr)
    (range : Activate.finishPC.toNat ≤ va.toNat ∧ va.toNat < Activate.finishPC.toNat + 8) :
    transSpecX cpu (finalConfig b a cfg) (fresh (GF := GF) b real r a word parent cpu rsw)
      va (phys va) := by
  have start : KA.kernelBase.toNat ≤ Activate.finishPC.toNat := by decide +kernel
  have stop : Activate.finishPC.toNat + 8 ≤ KA.kernelBase.toNat + KernelFields.length.toNat := by decide +kernel
  exact imageFetch cpu hc ram h yes small va ⟨Nat.le_trans start range.1,Nat.lt_of_lt_of_le range.2 stop⟩

theorem freshLoad (cpu : CPU) (hc : Config (GF := GF) cfg) (ram : b.ram.Within machine.ram)
    (h : Completed img b s u r a x word parent) (yes : prepared b = true)
    (small : Cursor.wide b.limit = false) :
    transSpecA cpu (finalConfig b a cfg) (fresh (GF := GF) b real r a word parent cpu rsw)
      (KernelResume.slot KernelExit.callerSP) (.Load .Data)
      (physical (KernelResume.slot KernelExit.callerSP)) := by
  rw [show physical (KernelResume.slot KernelExit.callerSP) =
    phys (KernelResume.slot KernelExit.callerSP) by decide +kernel]
  exact imageLoad cpu hc ram h yes small _ (by decide +kernel)

end M0.Runtime.Kspace.Table.Boot.KernelStart
