import M0.Runtime.Completeness

/-! A well-formed input contract completely determines the result of
resolving a hardware ID. The file-level entry points impose no additional
execution hypothesis beyond that for the selected logical index. -/

namespace M0.Runtime.Input
open MachCSL

section
variable {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (k : Fin i.config.harts)

theorem index : i.resources.ids.idxOf (i.hart k).val = k.val :=
  i.distinct.idxOf_getElem k.val k.isLt

theorem select :
    selectHart m dt pa fw (i.hart k).val = some ⟨i,k,rfl⟩ := by
  unfold selectHart
  split
  · rename_i h
    rw [i.decoded] at h
    contradiction
  rename_i r h
  obtain rfl := Option.some.inj (h.symm.trans i.decoded)
  dsimp only
  rw [dite_eq_left ⟨i.placement,i.distinct,i.present,i.supported⟩]
  rw [i.index k, dite_eq_left k.isLt]
  exact dite_eq_left rfl

end

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem checkDevice_eq (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) (budget : Nat) :
    checkDevice img dt pa fw (i.hart k).val budget = i.checkBoot k img budget := by
  rw [checkDevice, i.select, Option.bind_some, ite_eq_left ⟨fits,reserved,mapped⟩]

theorem checkStub_eq [Reset.StubWindow] (a : Reset.Args)
    (args : i.Stub k a) (fits : img.fits i.config = true) (budget : Nat) :
    checkStub img dt fw a budget = i.checkBoot k img budget := by
  have hv : a.hid.toNat = (i.hart k).val := by
    rw [args.id, bootHid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_trans (i.hartId_bound k) (by decide)
  rw [checkStub, ite_eq_left ⟨args.program,args.handler⟩, args.address, hv]
  exact i.checkDevice_eq k fits args.reserved
    (Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) args.mapped) budget

end M0.Runtime.Input
