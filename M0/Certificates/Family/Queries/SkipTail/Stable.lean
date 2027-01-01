import M0.Certificates.Family.Queries.FindNext.Registers

/-! The child iterator delegates the entire subtree to skip_current_node.
Its caller needs the eight callee-saved registers not spilled by either
of these two functions. UTF-8 validation saves and restores them itself. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
set_option maxRecDepth 32768
set_option maxHeartbeats 3600000

structure High (r t : Regs) : Prop where
  s4 : t.get 20 = r.get 20
  s5 : t.get 21 = r.get 21
  s6 : t.get 22 = r.get 22
  s7 : t.get 23 = r.get 23
  s8 : t.get 24 = r.get 24
  s9 : t.get 25 = r.get 25
  s10 : t.get 26 = r.get 26
  s11 : t.get 27 = r.get 27

namespace High

variable {r t u : Regs} {k : Reg}

theorem trans (a : High r t) (b : High t u) : High r u :=
  ⟨b.s4.trans a.s4,
    b.s5.trans a.s5,
    b.s6.trans a.s6,
    b.s7.trans a.s7,
    b.s8.trans a.s8,
    b.s9.trans a.s9,
    b.s10.trans a.s10,
    b.s11.trans a.s11⟩

theorem preserved (a : High r t) (lo : 20 ≤ k.toNat) (hi : k.toNat ≤ 27) :
    t.get k = r.get k := by
  have choices : ∀ k : Reg, 20 ≤ k.toNat → k.toNat ≤ 27 → k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by decide +kernel
  rcases choices k lo hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.s4
  · exact a.s5
  · exact a.s6
  · exact a.s7
  · exact a.s8
  · exact a.s9
  · exact a.s10
  · exact a.s11

def safe (pc : PAddr) : Bool :=
  match (program.lookup pc).bind (·.sites) with
  | none => false
  | some xs => ([20,21,22,23,24,25,26,27] : List Reg).all fun i => Early.keeps i xs

theorem step [Stack.Window] {mask : Mask} {d : Data} {pc npc : PAddr} {s v : Model}
    (path : Family.step mask d pc s = some (npc,v)) (ok : safe pc = true) :
    High s.regs v.regs := by
  obtain ⟨b,first,rest⟩ := Option.bind_eq_some_iff.mp path
  obtain ⟨xs,code,steps⟩ := Option.bind_eq_some_iff.mp rest
  simp only [safe,first,Option.bind_some,code,List.all_eq_true] at ok
  have hit : Reloc.sites d pc s xs = some (npc,v) :=
    Family.Compatible.sites_ok ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩ steps
  constructor <;> exact FindNext.Registers.sites (ok _ (by decide)) hit

end High

end M0.Runtime.Reloc.Family.Queries
