import M0.DeviceTree.Node.Name
import M0.DeviceTree.Node.Child

/-! Specialize the byte scanner to the first root property. Input
decoding supplies its string, its offset, and the accessible bounds. -/

namespace M0.Runtime.Node.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay

def nameOff (dt : File) := Fdt.word dt (Fdt.word dt 8 + 16)
def start (dt : File) := Fdt.word dt 12 + nameOff dt
def budget (dt : File) := Fdt.word dt 32 - nameOff dt

theorem fromRoot {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : Fdt.word dt (Fdt.word dt 8 + 8) = 3)
    (st : Bytes) (m : Memory) {r : RegMap}
    (ptr : r.get 13 = location pa (start dt)) (length : r.get 12 = 0)
    (limit : r.get 10 = count (budget dt)) :
    ∃ key z, Fdt.cstr dt (start dt) (budget dt) = some key ∧
      program.run i.config.ram loop (frame r st (blob pa dt :: m)) (2 * key.length + 1) =
        some (found, frame z st (blob pa dt :: m)) ∧
      Read r z pa (start dt + key.length) key.length := by
  obtain ⟨_, bound, endOk, _, key, hk⟩ := (firstChild i hn).prop hp
  have endKey : start dt + budget dt ≤ dt.size := by
    unfold start budget nameOff
    omega
  obtain ⟨z,h,post⟩ := scan i above mapped st m (r := r) (j := start dt) (used := 0)
    (left := budget dt) ptr length (by rw [Nat.zero_add]; exact limit) (by omega) endKey hk
  rw [Nat.zero_add] at post
  exact ⟨key,z,hk,h,post⟩

end M0.Runtime.Node.Name
