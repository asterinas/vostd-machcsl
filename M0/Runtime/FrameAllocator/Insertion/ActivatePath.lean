import M0.Runtime.FrameAllocator.Insertion.Activate

/-! A checked claim sequence binds the LR/SC loop, four payload
stores, the exclusive publication and the list pointer move. -/
namespace M0.Runtime.FrameAllocator.Insertion.Activate
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris
open Enlist (table)

set_option maxRecDepth 65536
set_option maxHeartbeats 2300000

structure StoreAt (pc : PAddr) (row : Row) (rt : Reg) (off : BitVec 12) (width : PAddr := 4) : Prop where
  decoded : row.op.ast = .STORE (off,.Regidx rt,.Regidx 9,8) := by rfl
  loc : CodeRange pc 4 := by decide +kernel
  npc : row.npc pc = pc+width := by decide +kernel

structure Code where
  loop : Claim.Loop
  prep : List Site
  first : Row
  second : Row
  order : Row
  vtable : Row
  flag : List Site
  publish : Row
  selectList : List Site
  upper : PAddr

structure Linked (pc : PAddr) (c : Code) : Prop where
  entry : c.loop.pc = pc
  src : c.loop.src = 11
  old : c.loop.old = 10
  expected : c.loop.expected = 12
  result : c.loop.result = 13
  prepare : ∀ s, Early.run c.loop.exitPC s c.prep imageBank = some (pc+24,prepared c.upper s)
  first : StoreAt (pc+24) c.first 0 0
  second : StoreAt (pc+28) c.second 0 8
  order : StoreAt (pc+32) c.order 18 16
  vtable : StoreAt (pc+36) c.vtable 10 48 2
  flag : ∀ s, Early.run (pc+38) s c.flag imageBank = some (pc+40,s.set 10 (-2))
  publish : StoreAt (pc+40) c.publish 10 40 2
  last : ∀ s, Early.run (pc+42) s c.selectList imageBank = some (pc+44,s.set 8 (s.regs.get 27))

def rows (pc : PAddr) (c : Code) :=
  c.loop.rows ++ code c.prep ++ [(pc+24,c.first),(pc+28,c.second),(pc+32,c.order),(pc+36,c.vtable)] ++
    code c.flag ++ [(pc+40,c.publish)] ++ code c.selectList

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} {b : BootConfig} {s : State} {lo : PAddr} {k : Nat}
    {pc : PAddr} {c : Code}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)
    (dyn : ∀ j, j < 8 → Claim.Dynamic cpu cfg K (Slot.va lo j) (Slot.pa b lo j))
    (link : Linked pc c) (h : Ready b s lo k) :
    Binary.path phys K cpu cfg pc (s.own cpu) (rows pc c) (pc+44)
      ((done c.upper b s lo k).own cpu) := by
  have ref := dyn 5 (by decide)
  have claim := c.loop.machine (s := s) cpu hc access ref (link.src.symm ▸ h.addr)
    (link.expected.symm ▸ h.unused) h.cell.unused
  rw [link.entry,link.old,link.result] at claim
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (link.prepare (claimed b s lo))
  let q := prepared c.upper (claimed b s lo)
  let u := write b lo 0 0 q
  let v := write b lo 1 0 u
  let w := write b lo 2 (BitVec.ofNat 64 k) v
  have left := Fill.store cpu hc access (s := q) (dyn 0 (by decide)) (pc+24) c.first
    9 0 0 0 (h.address 0 0) rfl ((h.cell.has 0).put _ _ _) link.first.decoded link.first.loc
  have right := Fill.store cpu hc access (s := u) (dyn 1 (by decide)) (pc+28) c.second
    9 0 8 0 (h.address 1 8) rfl (((h.cell.has 1).put _ _ _).put _ _ _) link.second.decoded link.second.loc
  have rank := Fill.store cpu hc access (s := v) (dyn 2 (by decide)) (pc+32) c.order
    9 18 16 (BitVec.ofNat 64 k) (h.address 2 16) h.order
    ((((h.cell.has 2).put _ _ _).put _ _ _).put _ _ _) link.order.decoded link.order.loc
  have data := Fill.store cpu hc access (s := w) (dyn 6 (by decide)) (pc+36) c.vtable
    9 10 48 table (h.address 6 48) rfl
    (((((h.cell.has 6).put _ _ _).put _ _ _).put _ _ _).put _ _ _) link.vtable.decoded link.vtable.loc
  have code := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (link.flag (linked c.upper b s lo k))
  let y := (linked c.upper b s lo k).set 10 (-2)
  have slot : Has s.mem (Slot.pa b lo 5) 8 := ⟨_,h.cell.unused⟩
  have count := Fill.store cpu hc access (s := y) ref (pc+40) c.publish
    9 10 40 (-2) (h.address 5 40) rfl
    (((((slot.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _) link.publish.decoded link.publish.loc
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (link.last (write b lo 5 (-2) y))
  rw [link.first.npc,BitVec.add_assoc] at left
  rw [link.second.npc,BitVec.add_assoc] at right
  rw [link.order.npc,BitVec.add_assoc] at rank
  rw [link.vtable.npc,BitVec.add_assoc] at data
  rw [link.publish.npc,BitVec.add_assoc] at count
  have stores := ((left.append right).append rank).append data
  exact ((((claim.append setup).append stores).append code).append count).append last

end M0.Runtime.FrameAllocator.Insertion.Activate
