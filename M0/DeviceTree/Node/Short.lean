import M0.DeviceTree.Ascii.Text
import M0.DeviceTree.Node.Named

/-! Connect names extracted by the FDT walk to bytes available to the
UTF-8 validator. Short ASCII names use its byte path exclusively. -/

namespace M0.Runtime.Node.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay

def ShortAscii (key : Fdt.Name) : Prop := key.length < 16 ∧ ∀ x ∈ key, x < 128

theorem keyBytes {dt : File} {pos len : Nat} {key : Fdt.Name}
    (h : Fdt.cstr dt pos len = some key) :
    key.length < len ∧ ∀ j < key.length, dt.byte (pos+j) ∈ key := by
  induction len generalizing key pos with
  | zero => contradiction
  | succ n ih =>
    rw [Fdt.cstr] at h
    dsimp only at h
    split at h
    · cases h; simp
    obtain ⟨tail, ht, cons⟩ := Option.map_eq_some_iff.mp h
    subst key
    obtain ⟨room, bytes⟩ := ih ht
    refine ⟨by simpa using room, ?_⟩
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      rw [show pos + j.succ = pos+1+j by omega]
      exact List.mem_cons_of_mem _ (bytes _ hj)

section
variable [win : Runtime.Stack.Window]

theorem shortText {bank : RamBank} {m : Memory} {dt : File} {pa : PAddr}
    {pos len : Nat} {key : Fdt.Name} (h : Fdt.cstr dt pos len = some key)
    (short : ShortAscii key) (endOk : pos + len ≤ dt.size)
    (file : ∀ st j, j < dt.size → Runtime.Stack.ByteAt bank st m (location pa j) (Dtb.byte dt j)) :
    Ascii.Text bank m (location pa pos) key.length := by
  obtain ⟨hk, ascii⟩ := short
  obtain ⟨room, bytes⟩ := keyBytes h
  refine ⟨by omega, ?_, ?_⟩
  · intro st j hj
    have bound := ascii _ (bytes j hj)
    have mem := file st (pos+j) (by omega)
    refine ⟨Dtb.byte dt (pos+j), ?_, ?_⟩
    · unfold Ascii.atByte Ascii.idx location
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact mem
    simp only [Dtb.byte, BitVec.toNat_ofNat]
    omega
  intro st j hj
  omega
end

theorem firstText {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (above : localBank.limit ≤ pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) (m : Memory) {key : Fdt.Name}
    (h : Fdt.cstr dt (start dt) (budget dt) = some key) (short : ShortAscii key) :
    Ascii.Text i.config.ram (blob pa dt :: m) (location pa (start dt)) key.length := by
  have data := (firstChild i hn).prop hp
  exact shortText h short (by unfold start budget nameOff; omega)
    (fun st => byteFile i above mapped st m)

end M0.Runtime.Node.Name
