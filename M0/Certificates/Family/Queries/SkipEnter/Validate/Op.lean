import M0.Certificates.Family.Queries.SkipEnter.Validate.Spec

/-! Arithmetic and conditional sites in the ASCII fast path. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a : PAddr} {caller v : Value} {j len size i : Nat}

theorem writeReg {i : Site} {tail : List Site} {pc : PAddr}
    (rd : BitVec 5) (op : Action) (x : Value)
    (effect : ∀ a b, r.core a b op = Regs.write b r rd (some x) := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (kind : i.act = .core op := by kernel_rfl)
    (nz : rd ≠ 0 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd x,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,effect,Regs.write,ite_eq_left nz,Option.bind_some,Value.force_eq,Option.map_some]

theorem cmp {i : Site} {tail : List Site} {pc : PAddr} {x y : PAddr}
    (rd a b : BitVec 5) (l : r.get a = .lit x) (u : r.get b = .lit y)
    (hp : pc = i.pc := by kernel_rfl) (kind : i.act = .alu rd (.sltu a b) := by kernel_rfl)
    (nz : rd ≠ 0 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd (.lit (if x.ult y then 1 else 0)),cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind];rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,Regs.integer,l,u,Value.sltu,ite_eq_right (show rd ≠ 0#5 from nz),Option.bind_some,Option.map_some]

theorem branch {i : Site} {pc : PAddr} (op : bop) (a b : BitVec 5) (off : BitVec 13)
    (x y : PAddr) (yes no : PAddr) (l : r.get a = .lit x) (u : r.get b = .lit y)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .core (.simple (.branch op a b off)) := by kernel_rfl)
    (taken : i.pc + off.signExtend 64 = yes := by kernel_rfl)
    (fall : i.row.npc i.pc = no := by kernel_rfl)
    (ok : a ≠ 0 ∧ (i.pc + off.signExtend 64).toNat % 2 = 0 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ [i] =
      some ((if bcond op x y then yes else no),Model.mk r cs) := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind];rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  rw [act,Regs.core,Regs.simple,ite_eq_left ok,l,u,Value.test,taken,fall]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
