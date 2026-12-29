import M0.Runtime.Allocation.Table

/-! Check the successful allocation branch and the linked call to memset.
The pointer passed to memset is the linear address of the returned page. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

structure FillLive (b : BootConfig) (r : RegMap) : Prop extends Live b r where
  link : r.get 1 = fillLink
  tablePtr : r.get 9 = direct (table b)
  linear : r.get 22 = offset

structure FillArgs (b : BootConfig) (r : RegMap) : Prop extends FillLive b r where
  target : r.get 10 = direct (table b)
  zero : r.get 11 = 0
  len : r.get 12 = tableSize b

def fillRegs (x size : PAddr) (r : RegMap) :=
  let u := (((r.set 12 1).set 22 0xffffffffffffffff).set 22 offset).set 9 (direct x)
  let t := ((u.set 10 (direct x)).set 11 0).set 12 size
  (t.set 1 (PcRel.upper (rv_pc% KA.copyBsp [41]) KA.memset)).set 1 fillLink

variable {b : BootConfig} {r t : RegMap}

theorem FillLive.keep (h : FillLive b r) (k : Keeps r t)
    (sp : t.get 2 = r.get 2) (ra : t.get 1 = r.get 1) : FillLive b t :=
  ⟨h.toLive.keep k sp,ra.trans h.link,(k 9 (by decide)).trans h.tablePtr,
    (k 22 (by decide)).trans h.linear⟩

theorem Live.args (h : Live b r) : FillArgs b (fillRegs (table b) (tableSize b) r) :=
  ⟨⟨⟨h.sp,h.count,h.page,h.todo⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem guard (bank : RamBank) (r : RegMap) (m : Memory) (ok : r.get 10 = 1) :
    program.step bank tableLink ⟨r,m⟩ = some ((rv_pc% KA.copyBsp [35]), ⟨r.set 12 1,m⟩) := by
  have eq : program.step bank tableLink ⟨r.set 10 1,m⟩ =
      some ((rv_pc% KA.copyBsp [35]), ⟨(r.set 10 1).set 12 1,m⟩) := by kernel_rfl
  rw [set_known _ _ _ ok] at eq
  exact eq

private theorem setup (bank : RamBank) (r : RegMap) (m : Memory) (x size : PAddr) :
    let u := (r.set 11 x).set 18 size
    program.step bank (rv_pc% KA.copyBsp [35]) ⟨u.set 12 1,m⟩ =
      some (fillStart, ⟨fillRegs x size u,m⟩) := by
  let u := (r.set 11 x).set 18 size
  let va := applyWord (· + ·) x offset
  let s := (((u.set 12 1).set 22 0xffffffffffffffff).set 22 offset).set 9 va
  have eq : program.step bank (rv_pc% KA.copyBsp [35]) ⟨u.set 12 1,m⟩ =
      some (fillStart, ⟨((((s.set 10 (applyWord (· + ·) 0#64 va)).set 11 0).set 12
        (applyWord (· + ·) 0#64 size)).set 1 (PcRel.upper (rv_pc% KA.copyBsp [41]) KA.memset)).set 1 fillLink,m⟩) := by
    unfold s va u
    kernel_rfl
  have e : va = direct x := by unfold va; rw [applyWord_eq, BitVec.add_comm]; rfl
  unfold s at eq
  simp only [e, applyWord_eq, BitVec.zero_add] at eq
  exact eq

theorem fillCall (b : BootConfig) (m : Memory) (ok : r.get 10 = 1)
    (address : r.get 11 = table b) (len : r.get 18 = tableSize b) :
    program.run b.ram tableLink ⟨r,m⟩ 2 =
      some (fillStart, ⟨fillRegs (table b) (tableSize b) r,m⟩) := by
  have call := setup b.ram r m (table b) (tableSize b)
  dsimp only at call
  rw [set_known _ _ _ address, set_known _ _ _ len] at call
  exact first (guard _ _ _ ok) (first call rfl)

end M0.Runtime.Allocation
