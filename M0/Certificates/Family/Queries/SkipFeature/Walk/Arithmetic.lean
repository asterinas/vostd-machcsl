import M0.Certificates.Family.Queries.SkipFeature.Walk.Spec

/-! The iterator tests bounds before subtracting. On these branches the
SLTU and mask sequence leaves the exact difference in the destination. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open SkipProperty (num)

theorem enough (room : k ≤ len) (small : len < 2^64) :
    bcond .BGEU (addr len) (addr k) = true := by
  simp only [bcond,Bool.not_eq_true',BitVec.ult,num small,
    num (Nat.lt_of_le_of_lt room small)]
  exact decide_eq_false (Nat.not_lt.mpr room)

theorem less (room : k ≤ len) (small : len < 2^64) :
    (addr len).ult (addr k) = false := by
  rw [BitVec.ult,num small,num (Nat.lt_of_le_of_lt room small)]
  exact decide_eq_false (Nat.not_lt.mpr room)

theorem diff (room : k ≤ len) : addr len - addr k = addr (len-k) := by
  have eq : addr len = addr (len-k) + addr k := by
    unfold addr
    rw [←BitVec.ofNat_add,Nat.sub_add_cancel room]
  rw [eq,BitVec.add_sub_cancel]

theorem plus (j k : Nat) : addr j + addr k = addr (j+k) := by
  unfold addr; rw [BitVec.ofNat_add]

theorem nonNull {i : M0.Early.Site} (off : BitVec 13) (continuePC : PAddr)
    (ptr : s.regs.get 10 = .ptr (addr j)) (small : j < 2^32)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .core (.simple (.branch .BEQ 10 0 off)) := by kernel_rfl)
    (fall : i.row.npc i.pc = continuePC := by kernel_rfl)
    (ok : (i.pc + off.signExtend 64).toNat % 2 = 0 := by decide +kernel) :
    Family.sites mask d pc s [i] = some (continuePC,s) := by
  have free : permits mask s i.act = true := by rw [kind]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind,act,Regs.core,Regs.simple,
    ite_eq_left ⟨by decide,ok⟩,ptr,show s.regs.get 0 = .lit 0 from rfl,Value.test,
    ite_eq_left ⟨by rw [num (by omega)];exact small,rfl⟩,fall]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
