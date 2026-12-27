import M0.DeviceTree.Node.Input

/-! Symbolic reduction at the boundaries of the actual linked blocks. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def sites (b : Piece) := b.sites.getD []

theorem one {bank : RamBank} {pc : PAddr} {s : Early.State} (b : Piece)
    (hp : program.lookup pc = some b := by kernel_rfl)
    (hx : b.sites = some (sites b) := by kernel_rfl) :
    program.run bank pc s 1 = Early.run pc s (sites b) bank := by
  have h := b.agrees
  rw [hx] at h
  have he : b.pc = pc := (Program.selected hp).1.symm
  rw [Program.run, Program.step, hp, Option.bind_some, h, he]
  cases Early.run pc s (sites b) bank <;> rfl

variable {bank : RamBank} {i : Site} {ops : List Site} {pc : PAddr} {r : RegMap}
  {st : Bytes} {m : Memory}

theorem core (npc : PAddr) (d : Reg) (v : PAddr)
    (hp : pc = i.pc := by kernel_rfl)
    (ok : ∀ mem, i.act.run i.pc (i.row.npc i.pc) ⟨r, mem⟩ bank =
      some (npc, ⟨r.set d v, mem⟩) := by intro mem; kernel_rfl) :
    Early.run pc (frame r st m) (i :: ops) bank =
      Early.run npc (frame (r.set d v) st m) ops bank := by
  rw [Early.run, ite_eq_left hp]
  unfold frame
  rw [ok, Option.bind_some]

theorem stackLoad (c : Context) (op : Load) (d rs : Reg) (k : BitVec 12)
    (va npc : PAddr) (off : Nat) (he : effective r rs k = va := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load op d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide)
    (hl : legal va op.width localBank = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) op.width = true :=
      by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va) = off :=
      by decide +kernel) :
    Early.run pc (frame r st m) (i :: ops) c.bank =
      Early.run npc (frame (r.set d (op.extend (read st off op.width))) st m) ops c.bank := by
  change (Span.mk initStackPA initStackSize st).covers (physical va) op.width = true at hc
  change (Span.mk initStackPA initStackSize st).offset (physical va) = off at ho
  unfold effective at he
  rw [Early.run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Load.run, frame, withWord_eq, applyWord_eq, he, c.legal hl, hd, Bool.and_self,
    ite_true, access, hc, Span.set, Span.read, ho, Option.map_some, Option.bind_some]

theorem stackStore (c : Context) (op : Store) (rs rt : Reg) (k : BitVec 12)
    (va npc : PAddr) (off : Nat) (he : effective r rs k = va := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .store op rs rt k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (hl : legal va op.width localBank = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) op.width = true :=
      by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va) = off :=
      by decide +kernel) :
    Early.run pc (frame r st m) (i :: ops) c.bank =
      Early.run npc (frame r (write st off op.width (op.value (r.get rt))) m) ops c.bank := by
  change (Span.mk initStackPA initStackSize st).covers (physical va) op.width = true at hc
  change (Span.mk initStackPA initStackSize st).offset (physical va) = off at ho
  unfold effective at he
  rw [Early.run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Store.run, frame, withWord_eq, applyWord_eq, he, c.legal hl,
    ite_true, access, hc, Span.set, ho, Option.map_some, Option.bind_some]

theorem branch (op : bop) (rs rt : Reg) (imm : BitVec 13) (take : Bool) (dest : PAddr)
    (cond : bcond op (r.get rs) (r.get rt) = take)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .core (.simple (.branch op rs rt imm)) := by kernel_rfl)
    (hd : rs ≠ 0 := by decide +kernel)
    (hal : (pc + BitVec.signExtend 64 imm).toNat % 2 = 0 := by decide +kernel)
    (hn : (if take then pc + BitVec.signExtend 64 imm else i.row.npc i.pc) = dest :=
      by kernel_rfl) :
    Early.run pc (frame r st m) (i :: ops) bank = Early.run dest (frame r st m) ops bank := by
  subst pc dest
  simp only [Early.run, ite_true, ha, Act.run, Action.compute, computeSimple, ite_eq_left (And.intro hd hal),
    withWord_eq, frame, cond, Option.map_some, Option.bind_some]

end M0.Runtime.Node
