import M0.Runtime.Input

/-! Construct the input contract directly from a DTB, its firmware
placement and a hardware hart ID. No expected RAM size or count of
enabled CPUs is needed. -/
namespace M0.Runtime
open MachCSL

structure Selection (m : MachineConfig) (dt : File) (pa : PAddr) (fw hid : Nat) where
  input : Input m dt pa fw
  index : Fin input.config.harts
  selected : (input.hart index).val = hid

private def supported (m : MachineConfig) (b : BootConfig) : Decidable (b.SupportedBy m) :=
  decidable_of_iff
    (0 < b.harts ∧ b.ram.base % 4096 = 0 ∧ b.ram.size % 4096 = 0 ∧
      b.ram.limit < 2^64 ∧ b.firmwareBytes + b.dtbReserve < b.ram.size ∧
      b.dtbReserve % 4096 = 0 ∧ 40 ≤ b.dtbBytes ∧ b.dtbBytes ≤ b.dtbReserve ∧
      b.harts ≤ m.harts ∧ m.ram.base ≤ b.ram.base ∧ b.ram.limit ≤ m.ram.limit) (by
        constructor
        · rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
          exact ⟨⟨a,b,c,d,e,f,g,h⟩,i,j,k⟩
        · rintro ⟨⟨a,b,c,d,e,f,g,h⟩,i,j,k⟩
          exact ⟨a,b,c,d,e,f,g,h,i,j,k⟩)

def selectHart (m : MachineConfig) (dt : File) (pa : PAddr) (fw hid : Nat) :
    Option (Selection m dt pa fw hid) := do
  match decoded : discover dt with
  | none => none
  | some r =>
    let b := r.config dt pa fw
    letI := supported m b
    if h : pa.toNat < r.ram.limit ∧ r.ids.Nodup ∧
        (∀ id ∈ r.ids, id < m.harts) ∧ b.SupportedBy m then
      let i : Input m dt pa fw := ⟨r,decoded,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
      let j := r.ids.idxOf hid
      if hj : j < i.config.harts then
        let k : Fin i.config.harts := ⟨j,hj⟩
        if hk : (i.hart k).val = hid then some ⟨i,k,hk⟩ else none
      else none
    else none

end M0.Runtime
