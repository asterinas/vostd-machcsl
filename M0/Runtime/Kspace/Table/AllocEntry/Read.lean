import M0.Runtime.Kspace.Table.AllocEntry.Spec

/-! Read one byte in a live mapped descriptor. Parent and child
levels use offset three, while the deletion bit is at offset two. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 540000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {b : BootConfig}
    {s : State} {a : PAddr} {l : BitVec 8}

private theorem lbu {off : BitVec 12} {K : IProp GF} {va pa : PAddr} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (access : Access cpu cfg K) (ram : inRam pa 1)
    (read : transSpecA cpu cfg K va (.Load .Data) pa)
    (pc : PAddr) (row : Row) (rs rd : Reg)
    (ptr : s.regs.get rs + off.signExtend 64 = va) (word : Report.Word s.mem pa 1 l)
    (decoded : row.op.ast = .LOAD (off,.Regidx rs,.Regidx rd,true,1))
    (nz : rd ≠ 0) (range : CodeRange pc 4) :
    Binary.path phys K cpu cfg pc (s.own cpu)
      [(pc,row)] (row.npc pc) ((s.set rd (l.setWidth 64)).own cpu) := by
  have op := execSpecF_lbuMapped cpu cfg false KA.rootPPN hc.hok K access.token
    pc (row.npc pc) off rd rs nz s.regs pa (.own 1) l ram (by rw [ptr]; exact read)
  rw [← decoded] at op
  have own := Early.access_own (GF := GF) word
  exact access.step (i := row) hc (op.memAccess own)
    (Binary.done cpu _ _ _) (range.start (by decide))

theorem loadField (i : Nat) (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (f : Slot.Frame b a) (pc : PAddr) (row : Row) (rs rd : Reg)
    (ptr : s.regs.get rs = Slot.va a 0)
    (word : Report.Word s.mem (Slot.pa b a 0 + BitVec.ofNat 64 i) 1 l)
    (small : i < 8 := by decide)
    (decoded : row.op.ast = .LOAD (BitVec.ofNat 12 i,.Regidx rs,.Regidx rd,true,1) := by rfl)
    (nz : rd ≠ 0 := by decide) (range : CodeRange pc 4 := by decide +kernel) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg pc (s.own cpu)
      [(pc,row)] (row.npc pc) ((s.set rd (l.setWidth 64)).own cpu) := by
  have dyn := Slot.field (rsw := rsw) cpu hc p cov ram f (j := 0) (i := i) (n := 1)
    (by decide) small (by omega) (by decide) (Nat.mod_one _)
  have read := Slot.translateField (rsw := rsw) cpu hc p cov ram f (j := 0) (i := i)
    (by decide) small (.Load .Data) (Or.inr (Or.inl rfl)) rfl
  have extend : (BitVec.ofNat 12 i).signExtend 64 = BitVec.ofNat 64 i := by
    have msb : (BitVec.ofNat 12 i).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat]
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega
  exact lbu (off := BitVec.ofNat 12 i) cpu hc (Tree.access cpu hc b rsw) dyn.ram read pc row rs rd
    (by rw [ptr,extend]) word decoded nz range

theorem loadLevel (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (f : Slot.Frame b a) (pc : PAddr) (row : Row) (rs rd : Reg)
    (ptr : s.regs.get rs = Slot.va a 0)
    (word : Report.Word s.mem (Slot.pa b a 0 + 3) 1 l)
    (decoded : row.op.ast = .LOAD (3,.Regidx rs,.Regidx rd,true,1) := by rfl)
    (nz : rd ≠ 0 := by decide) (range : CodeRange pc 4 := by decide +kernel) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg pc (s.own cpu)
      [(pc,row)] (row.npc pc) ((s.set rd (l.setWidth 64)).own cpu) := by
  exact loadField (rsw := rsw) 3 cpu hc p cov ram f pc row rs rd ptr word (by decide) decoded nz range

end M0.Runtime.Kspace.Table.AllocEntry
