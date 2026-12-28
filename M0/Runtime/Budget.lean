import M0.Runtime.Pools
import M0.Memory.FrameMeta.Pages
import M0.Runtime.Init.Processors.Dispatch

/-! Joint capacity obligations for the AP pointer table, the per-AP
copies of the linked CPU-local template, and the frame descriptors.
These lemmas describe space in the selected region. They do not assume
that the allocator, the copy loop or any secondary CPU has run. -/
namespace M0.Runtime
open MachCSL M0.Regions.Normalize M0.Allocator M0.Processors

def localBytes := RegionLayout.pageBytes (KA.cpuLocalEnd.toNat - KA.cpuLocal.toNat)

theorem template : KA.cpuLocal.toNat < KA.cpuLocalEnd.toNat ∧ localBytes = 4096 := by
  decide +kernel

def copiesStart (b : BootConfig) := (layoutFor b).kernelEnd + Request.bytesFor b.harts
def copyStart (b : BootConfig) (j : Nat) := copiesStart b + j * localBytes
def metaStart (b : BootConfig) := copyStart b (b.harts - 1)
/-- The descriptor array is a single contiguous request. The machine
tries the rest of the low pool first and then the selected high pool. -/
def lowRoom (b : BootConfig) :=
  metaStart b + FrameMeta.bytesFor b.ram ≤ min b.dtbStart (2^32)

def highRoom (b : BootConfig) :=
  FrameMeta.bytesFor b.ram ≤ max (Pools.middleBytes (layoutFor b)) (Pools.lastBytes (layoutFor b))

/-- The AP table and copies precede the descriptor request. They use
the low pool in the boot path proved up to the formatting call. -/
def room (b : BootConfig) :=
  metaStart b ≤ min b.dtbStart (2^32) ∧ (lowRoom b ∨ highRoom b)

instance (b : BootConfig) : Decidable (lowRoom b) := by unfold lowRoom; infer_instance
instance (b : BootConfig) : Decidable (highRoom b) := by unfold highRoom; infer_instance
instance (b : BootConfig) : Decidable (room b) := by unfold room; infer_instance

theorem lowRoom.room {b : BootConfig} (h : lowRoom b) : room b :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) h,Or.inl h⟩

theorem room.dtb {b : BootConfig} (h : room b) : metaStart b ≤ b.dtbStart :=
  Nat.le_trans h.1 (Nat.min_le_left ..)

theorem room.low {b : BootConfig} (h : room b) : metaStart b ≤ 2^32 :=
  Nat.le_trans h.1 (Nat.min_le_right ..)

theorem lowRoom.dtb {b : BootConfig} (h : lowRoom b) :
    metaStart b + FrameMeta.bytesFor b.ram ≤ b.dtbStart :=
  Nat.le_trans h (Nat.min_le_left ..)

theorem lowRoom.low {b : BootConfig} (h : lowRoom b) :
    metaStart b + FrameMeta.bytesFor b.ram ≤ 2^32 :=
  Nat.le_trans h (Nat.min_le_right ..)

theorem lowRoom.metadata {b : BootConfig} (h : lowRoom b) : FrameMeta.fitsGap (layoutFor b) := by
  change (layoutFor b).kernelEnd + FrameMeta.bytesFor b.ram ≤ b.dtbStart
  unfold lowRoom metaStart copyStart copiesStart at h
  omega

theorem room.copies {b : BootConfig} (h : room b) (_hb : b.Valid) (v : (layoutFor b).Valid)
    (j : Fin (b.harts - 1)) :
    copiesStart b ≤ copyStart b j ∧ copyStart b j % 4096 = 0 ∧
    copyStart b j + localBytes ≤ metaStart b ∧ metaStart b ≤ b.dtbStart ∧
    ∀ k : Fin (b.harts - 1), j < k → copyStart b j + localBytes ≤ copyStart b k := by
  have hk := v.kernelPage
  have hd := h.dtb
  unfold metaStart copyStart copiesStart Request.bytesFor at hd ⊢
  rw [template.2] at hd ⊢
  refine ⟨by omega,by omega,by omega,hd,?_⟩
  intro k hj
  omega

theorem room.descriptors {b : BootConfig} (h : room b)
    (v : (layoutFor b).Valid) : metaStart b % 4096 = 0 ∧
    b.ram.base ≤ metaStart b ∧ metaStart b ≤ min b.dtbStart (2^32) := by
  have hk := v.kernelPage
  have hl : b.ram.base < (layoutFor b).kernelEnd := Nat.lt_trans v.before v.kernel
  refine ⟨?_,?_,h.1⟩ <;> unfold metaStart copyStart copiesStart Request.bytesFor <;>
    rw [template.2] <;> omega

theorem lowRoom.descriptors {b : BootConfig} (h : lowRoom b)
    (v : (layoutFor b).Valid) : metaStart b % 4096 = 0 ∧
    b.ram.base ≤ metaStart b ∧ metaStart b + FrameMeta.bytesFor b.ram ≤ min b.dtbStart (2^32) :=
  ⟨(h.room.descriptors v).1,(h.room.descriptors v).2.1,h⟩

namespace Input
variable {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat} (i : Input m dt pa fw)

theorem table (lo : 1 < i.config.harts) (v : (layoutFor i.config).Valid)
    (h : room i.config) {r : FreeRAM}
    (hf : r.allows (layoutFor i.config).main.start (layoutFor i.config).main.size.toNat = true) :
    let c := initialFor (layoutFor i.config)
    let len := Request.bytesFor i.config.harts
    c.Fits c.tail len ∧ m.ram.contains c.tail len ∧
    (c.advance c.tail len).tail.toNat = copiesStart i.config ∧
    Cursor.Valid (r.takeRange c.tail len) (c.advance c.tail len) m.ram := by
  let c := initialFor (layoutFor i.config)
  let len := Request.bytesFor i.config.harts
  have hv : Cursor.Valid r c m.ram :=
    (initialFor_valid (r := r) v hf).widen i.supported.bank
  have base : c.tail.toNat = (layoutFor i.config).kernelEnd := v.mainSize.1
  have lim : c.limit.toNat = i.config.dtbStart :=
    Nat.mod_eq_of_lt (Nat.lt_trans v.blob (Nat.lt_trans v.after v.top))
  have bounds := Request.bounds lo (Nat.le_of_lt i.count.2)
  have fits : c.Fits c.tail len := by
    refine ⟨Nat.le_refl _,hv.aligned,bounds.1,bounds.2.1,?_⟩
    rw [lim,base]
    have hd := h.dtb
    unfold metaStart copyStart copiesStart at hd
    unfold len
    omega
  exact ⟨fits,hv.inside fits,fits.noWrap.trans (congrArg (· + len) base),hv.advance fits⟩

end Input
end M0.Runtime
