/-
MachCSL: the CSR family at User privilege, part 2 -- the DEFAULT class
(lane U1-X3; Rocq `UserCsr.v` §3, the "chain the false branches linearly"
half of its traversal).

The V2 dispatcher tests literal numbers and eleven ranges. The literal
mask below covers the constants in LeanRV64D.SysRegs.is_CSR_accessible.
The Lean kernel checks each missed literal against the mask as it simplifies
the dispatcher at a symbolic CSR number. The remaining cases are checked by
UExecCsrTab.
-/
import MachCSL.UExecCsrBase

namespace MachCSL

variable [platform : Board]

open Sail
open Sail.ArchSem (InstructionEffect)
open LeanRV64D LeanRV64D.Functions

/-! ## The default class -/

/-- The dispatchers' literal clauses as a bitmask (bit `n` set iff `n` is a
literal arm): the kernel tests membership with two GMP operations (a
`List.contains` over `Nat` literals costs ~80µs per comparison in the kernel). -/
def uxrLitMask : Nat :=
  36648395856342730055296984112411208899296719027344655312011862051754270023038287425792415148048739504212701733562190386397034978660154103502723346394462291692247493693857505635244652150162219242386414029064433296077704318507423224687805940592139429192671066716076536263802011958733398861659931212295571487443915781108232445404593176928381304913761118582407239455217504187382552470686349445408126731862793752011991109851420456355500116247667822540929771541516098972449064620008995539595594153746062135706401462509273137178169609578718782279142176762734595973409893673569169492606505427556068228961666718584216588660557592903011624715706516587348207566363958976938356702063821205088624383661884035918388450321526873829144701515440170046648480796695058857455492119770226712024307158635755030822300451159332683387579948499095689655880211515664772808293279515856549521900570558470388960473715597143387463138989901829814219037267101285545370692643619588242516613930672462886083000868035735865604730952118139197977219532729062669437615577843029870934053145967685000333417949369704930643221230727165315824140891521622197224720625755441492353465764412784729163422282974990

/-- Bit `n` of a mask. -/
def uxrBit (m n : Nat) : Bool := (m >>> n) % 2 == 1

/-- A counter-shaped range clause: `csr[11:5] = k` and `csr[4:0] ≥ 3` (the
model's guard, verbatim). -/
def uxrHpm (c : BitVec 12) (k : BitVec 7) : Bool :=
  (Sail.BitVec.extractLsb c 11 5 == k) && (BitVec.toNatInt (Sail.BitVec.extractLsb c 4 0) ≥b 3)

/-- **The default class**: no literal clause, no range clause. -/
def uxrDflt (c : BitVec 12) : Bool :=
  !(uxrBit uxrLitMask c.toNat) &&
  !(Sail.BitVec.extractLsb c 11 4 == 0x3A#8) && !(Sail.BitVec.extractLsb c 11 4 == 0x3B#8) &&
  !(Sail.BitVec.extractLsb c 11 4 == 0x3C#8) && !(Sail.BitVec.extractLsb c 11 4 == 0x3D#8) &&
  !(Sail.BitVec.extractLsb c 11 4 == 0x3E#8) &&
  !(uxrHpm c 0b0011001#7) && !(uxrHpm c 0b1011000#7) && !(uxrHpm c 0b1011100#7) &&
  !(uxrHpm c 0b1100000#7) && !(uxrHpm c 0b1100100#7) && !(uxrHpm c 0b0111001#7)

private theorem uxr_not_lit {c : BitVec 12} (h : uxrDflt c = true) (n : BitVec 12)
    (hn : uxrBit uxrLitMask n.toNat = true) : (c == n) = false := by
  apply beq_eq_false_iff_ne.mpr
  rintro rfl
  simp [uxrDflt, hn] at h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- `is_CSR_accessible` on the default class: `false`, reading nothing. -/
theorem uxr_isAcc_dflt (c : BitVec 12) (p : Privilege) (acc : CSRAccessType) (h : uxrDflt c = true) :
    is_CSR_accessible c p acc = pure false := by
  have h' := h
  simp only [uxrDflt, uxrHpm, Bool.and_eq_true, Bool.not_eq_true'] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h'
  unfold is_CSR_accessible
  simp (config := { maxSteps := 300000 }) (disch := decide) only
    [uxr_not_lit h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Bool.false_eq_true, ite_false]

end MachCSL
