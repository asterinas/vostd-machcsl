import M0.Code.Advance
import M0.Runtime.Geometry.Conditions
import M0.Memory.Regions.Normalize.Table

/-! Loop invariant shared by the input scans and output writer.
The input occupies k records. Register a1 and the scratch count track
the independent number of records already emitted. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

def word (a : Nat) := BitVec.ofNat 64 a
def mv (x : Addr) := applyWord (· + ·) 0 x
def cursor := rv_next% base [144]
def emit := rv_next% base [246]

def regsFor (k : Nat) (r : RegMap) (n x h : Addr) :=
  let r := (((r.set 2 sp).set 5 0xaaaaaaaaaaaaaaab).set 6 tmp).set 8 Collect.output
  let r := (((r.set 9 destination).set 10 (destination + (word (k * 24)))).set 11 n).set 12 (tmp + 0x3000)
  let r := (((r.set 13 (word ((k - 1) * 24))).set 14 (destination + 0x28)).set 15 x).set 16 (destination + 0x20)
  ((r.set 17 0x1ff).set 18 h).set 19 0x3000 |>.set 20 (word (k * 24))

def fixedFor (k : Nat) (r : RegMap) : Prop :=
  r.get 2 = sp ∧ r.get 5 = 0xaaaaaaaaaaaaaaab ∧ r.get 6 = tmp ∧
  r.get 8 = Collect.output ∧ r.get 9 = destination ∧
  r.get 10 = (destination + (word (k * 24))) ∧ r.get 12 = (tmp + 0x3000) ∧
  r.get 13 = (word ((k - 1) * 24)) ∧ r.get 14 = (destination + 0x28) ∧
  r.get 16 = (destination + 0x20) ∧ r.get 17 = 0x1ff ∧
  r.get 19 = 0x3000 ∧ r.get 20 = (word (k * 24))

def preparedFor (k : Nat) (m : Memory) (n x h z tag : Addr) (s : Early.State) : Prop :=
  fixedFor k s.regs ∧ s.regs.get 11 = n ∧ s.regs.get 15 = x ∧ s.regs.get 18 = h ∧
    s.regs.get 29 = z ∧ s.regs.get 7 = tag ∧ s.mem = m

def stageFor (k : Nat) (m : Memory) (n x h : Addr) (s : Early.State) : Prop :=
  fixedFor k s.regs ∧ s.regs.get 11 = n ∧ s.regs.get 15 = x ∧ s.regs.get 18 = h ∧ s.mem = m

/-- Normal form of the unchanged register equalities used to reduce
`obligations` without comparing entire symbolic register maps. -/
def restored (k : Nat) : Prop :=
  (sp : Addr) = sp ∧ (0xaaaaaaaaaaaaaaab : Addr) = 0xaaaaaaaaaaaaaaab ∧ (tmp : Addr) = tmp ∧
  (Collect.output : Addr) = Collect.output ∧ (destination : Addr) = destination ∧
  ((destination + (word (k * 24))) : Addr) = (destination + (word (k * 24))) ∧ ((tmp + 0x3000) : Addr) = (tmp + 0x3000) ∧
  ((word ((k - 1) * 24)) : Addr) = (word ((k - 1) * 24)) ∧ ((destination + 0x28) : Addr) = (destination + 0x28) ∧
  ((destination + 0x20) : Addr) = (destination + 0x20) ∧ (0x1ff : Addr) = 0x1ff ∧
  (0x3000 : Addr) = 0x3000 ∧ ((word (k * 24)) : Addr) = (word (k * 24))

theorem restored_ok (k : Nat) : restored k := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem regsFor_eq {k : Nat} {r : RegMap} {n x h : Addr} (ok : fixedFor k r)
    (hn : r.get 11 = n) (hx : r.get 15 = x) (hh : r.get 18 = h) : regsFor k r n x h = r := by
  obtain ⟨h2,h5,h6,h8,h9,h10,h12,h13,h14,h16,h17,h19,h20⟩ := ok
  unfold regsFor
  dsimp only
  rw [set_known r _ _ h2,set_known r _ _ h5,set_known r _ _ h6,set_known r _ _ h8,
    set_known r _ _ h9,set_known r _ _ h10,set_known r _ _ hn,set_known r _ _ h12,
    set_known r _ _ h13,set_known r _ _ h14,set_known r _ _ hx,set_known r _ _ h16,
    set_known r _ _ h17,set_known r _ _ hh,set_known r _ _ h19,set_known r _ _ h20]

end M0.Runtime.Geometry.Normalize
