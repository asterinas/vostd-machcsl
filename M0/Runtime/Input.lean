import MachCSL.Configured
import M0.DeviceTree.DeviceTree

/-! Physical placement is provided by firmware. Hart IDs and the RAM
range come from the FDT. In particular, a logical CPU index need not
be the physical hart ID. -/
namespace M0.Runtime
open MachCSL

def Resources.config (r : Resources) (dt : File) (pa : PAddr) (firmware : Nat) : BootConfig :=
  ⟨r.ram, r.ids.length, firmware, r.ram.limit - pa.toNat, dt.size⟩

/-- This is an input contract. It makes no assumptions about registers
returned by the kernel's parser or about its control flow. -/
structure Input (m : MachineConfig) (dt : File) (pa : PAddr) (firmware : Nat) where
  resources : Resources
  decoded : discover dt = some resources
  placement : pa.toNat < resources.ram.limit
  distinct : resources.ids.Nodup
  present : ∀ id ∈ resources.ids, id < m.harts
  supported : (resources.config dt pa firmware).SupportedBy m

namespace Input
variable {m : MachineConfig} {dt : File} {pa : PAddr} {firmware : Nat}
  (i : Input m dt pa firmware)

def config := i.resources.config dt pa firmware

/-- Use a larger machine with the same firmware-visible RAM, enabled
hart IDs and DTB. The kernel's BootConfig is definitionally unchanged. -/
def expand (target : MachineConfig) (cores : m.harts ≤ target.harts)
    (bank : m.ram.Within target.ram) : Input target dt pa firmware where
  resources := i.resources
  decoded := i.decoded
  placement := i.placement
  distinct := i.distinct
  present := fun id h => Nat.lt_of_lt_of_le (i.present id h) cores
  supported := ⟨i.supported.valid, Nat.le_trans i.supported.harts cores,
    Nat.le_trans bank.1 i.supported.bank.1, Nat.le_trans i.supported.bank.2 bank.2⟩

theorem address : i.config.dtb = pa := by
  apply BitVec.eq_of_toNat_eq
  have ht := i.placement
  unfold config
  rw [i.supported.valid.dtb_toNat]
  change i.resources.ram.limit - (i.resources.ram.limit - pa.toNat) = pa.toNat
  omega

include i in
theorem dtb_ram : m.ram.contains pa dt.size := by
  have h : m.ram.contains i.config.dtb dt.size := i.supported.dtb_ram
  rw [i.address] at h
  exact h

def hart (cpu : Fin i.config.harts) : m.Hart :=
  ⟨i.resources.ids.get cpu, i.present _ (List.get_mem _ _)⟩

theorem injective {j k : Fin i.config.harts} (h : i.hart j = i.hart k) : j = k :=
  Fin.ext (i.distinct.eq_of_getElem_eq j.isLt k.isLt (congrArg (fun x : m.Hart => x.val) h))

theorem boot [platform : Board] (i : Input machine dt pa firmware)
    {s : MState} {img : BootImage} (hm : machine.Valid)
    (hb : bootFacts img s) (cpu : Fin i.config.harts)
    (j : Nat) (hj : j < dt.size)
    (loaded : ∀ k, k < dt.size → img.byte (pa.toNat + k) = BitVec.ofNat 8 (dt.byte k)) :
    (s.regs (i.hart cpu) .mhartid).toNat = i.resources.ids.get cpu ∧
    s.mem.read (hartAgent (i.hart cpu)) (s.tv (i.hart cpu)) (pa + BitVec.ofNat 64 j) =
      some (BitVec.ofNat 8 (dt.byte j)) := by
  have hr := hm.bank.subrange i.dtb_ram j 1 hj (by omega)
  refine ⟨(hm.boot hb (i.hart cpu) _ hr).1, ?_⟩
  rw [hb.readFor hm.bank, ite_eq_left hr, hm.bank.offset i.dtb_ram j hj, loaded j hj]

end Input
end M0.Runtime
