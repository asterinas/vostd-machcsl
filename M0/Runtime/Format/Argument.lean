import M0.Runtime.Format.Rules

/-! Interpret the first formatting tag, select the first argument,
and call its formatter through the pointer stored by write_log. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

def tagged (r : RegMap) (d : LogFrame := .metadata) :=
  let s := (((regs r d).set 20 0xc0).set 23 0).set 21 writerPC
  (((s.set 22 0x80).set 10 0x60000000).set 24 0xc0).set 25 0x60000020

def chosen (r : RegMap) (d : LogFrame := .metadata) :=
  ((tagged r d).set 10 0xc000000000000000).set 19 (formatString + 1)

def argument (r : RegMap) (d : LogFrame := .metadata) :=
  let s := ((chosen r d).set 10 0).set 11 (d.caller + 0x28)
  (((s.set 10 (d.caller+15)).set 12 levelPC).set 11 (localSP d)).set 1 (rv_pc% KA.fmtWrite [35])

def formatter (xs : Bytes) (d : LogFrame := .metadata) :=
  write (write (write xs (d.top - 0x70) 8 (KA.serialPort+2)) (d.top - 0x68) 8 vtable) (d.top - 0x60) 8 0x60000020

variable {r : RegMap} {st : Bytes} {rest : Memory} {img : Image} {b : BootConfig}

private theorem skip {i : Site} {ops : List Site} {pc : PAddr} (npc : PAddr)
    (hp : pc = i.pc := by kernel_rfl)
    (ok : ∀ mem, i.act.run i.pc (i.row.npc i.pc) ⟨r,mem⟩ Allocation.imageBank =
      some (npc,⟨r,mem⟩) := by intro mem; kernel_rfl) :
    Early.run pc (frame r st rest) (i :: ops) Allocation.imageBank =
      Early.run npc (frame r st rest) ops Allocation.imageBank := by
  rw [Early.run,ite_eq_left hp]
  unfold frame
  rw [ok,Option.bind_some]

theorem tagRun (d : LogFrame) (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory st rest))
    (arg : r.get 12 = formatString) :
    Early.run tagPC (frame (regs r d) st rest) tags Allocation.imageBank =
      some ((rv_pc% KA.fmtWrite [40]),frame (tagged r d) st rest) := by
  have step : Early.run tagPC (frame (regs (r.set 12 formatString) d) st rest) tags Allocation.imageBank =
      some ((rv_pc% KA.fmtWrite [40]),frame (tagged (r.set 12 formatString) d) st rest) := by
    unfold tags
    rw [load .lbu 20 12 0 formatString (rv_pc% KA.fmtWrite [18]) (data.tag.word ro),
      skip (rv_pc% KA.fmtWrite [19]),Node.core (rv_pc% KA.fmtWrite [20]) 23 0,
      load .ld 21 9 24 (vtable+24) (rv_pc% KA.fmtWrite [21]) (data.writer.word ro)]
    cases d <;> kernel_rfl
  rw [set_known _ _ _ arg] at step
  exact step

theorem chooseRun (d : LogFrame) (arg : r.get 12 = formatString) :
    Early.run (rv_pc% KA.fmtWrite [40]) (frame (tagged r d) st rest) choose Allocation.imageBank =
      some ((rv_pc% KA.fmtWrite [26]),frame (chosen r d) st rest) := by
  have step : Early.run (rv_pc% KA.fmtWrite [40]) (frame (tagged (r.set 12 formatString) d) st rest)
      choose Allocation.imageBank =
      some ((rv_pc% KA.fmtWrite [26]),frame (chosen (r.set 12 formatString) d) st rest) := by kernel_rfl
  rw [set_known _ _ _ arg] at step
  exact step

theorem invokeRun (d : LogFrame)
    (first : Report.Word (Node.Cpus.memory st rest) (physical (d.caller+0x28)) 8 (d.caller+15))
    (target : Report.Word (Node.Cpus.memory st rest) (physical (d.caller+0x30)) 8 levelPC) :
    Early.run (rv_pc% KA.fmtWrite [26]) (frame (chosen r d) st rest) invoke Allocation.imageBank =
      some (levelPC,frame (argument r d) (formatter st d) rest) := by
  unfold invoke
  rw [Node.core (rv_pc% KA.fmtWrite [27]) 10 0,Node.core (rv_pc% KA.fmtWrite [28]) 11 (d.caller+0x28) (ok := by intro; cases d <;> kernel_rfl),
      load .ld 10 11 0 (d.caller+0x28) (rv_pc% KA.fmtWrite [29]) first,
      load .ld 12 11 8 (d.caller+0x30) (rv_pc% KA.fmtWrite [30]) target,
      save (localSP d) 18 0 (rv_pc% KA.fmtWrite [31]) (d.top - 0x70),
      save (localSP d) 9 8 (rv_pc% KA.fmtWrite [32]) (d.top - 0x68),
      save (localSP d) 25 16 (rv_pc% KA.fmtWrite [33]) (d.top - 0x60)]
  cases d <;> kernel_rfl

theorem keepStackAt (d : LogFrame) {a : PAddr} {n : Nat} {v : BitVec (8*n)} {xs : Bytes}
    (h : Report.Word (Node.Cpus.memory st rest) a n v)
    (eq : ∀ j, d.top ≤ j → xs j = st j)
    (lo : initStackPA.toNat + d.top ≤ a.toNat := by first | cases ‹LogFrame› <;> decide +kernel | cases ‹LogSite› <;> decide +kernel) :
    Report.Word (Node.Cpus.memory xs rest) a n v := by
  let old := Span.mk initStackPA initStackSize st
  let new := Span.mk initStackPA initStackSize xs
  by_cases hit : old.covers a n = true
  · apply (Allocation.head_word (s := new) hit).mpr
    refine Eq.trans ?_ ((Allocation.head_word (s := old) hit).mp h)
    apply Allocation.read_ext
    intro j _
    apply eq
    change d.top ≤ a.toNat - initStackPA.toNat + j
    omega
  exact (Allocation.cons_word (s := new) hit).mpr ((Allocation.cons_word (s := old) hit).mp h)


theorem keepStack {a : PAddr} {n : Nat} {v : BitVec (8*n)} {xs : Bytes}
    (h : Report.Word (Node.Cpus.memory st rest) a n v)
    (eq : ∀ j, 0x3d80 ≤ j → xs j = st j)
    (lo : Report.log.toNat ≤ a.toNat := by decide +kernel) :
    Report.Word (Node.Cpus.memory xs rest) a n v :=
  keepStackAt .metadata h eq lo

structure LevelArgs (d : LogFrame) (m : Memory) : Prop where
  level : Report.Word m (physical (d.caller+15)) 1 6
  first : Report.Word m (physical (d.caller+0x28)) 8 (d.caller+15)
  target : Report.Word m (physical (d.caller+0x30)) 8 levelPC

theorem invokeFromStack (d : LogFrame) (r : RegMap) (h : LevelArgs d (Node.Cpus.memory st rest)) :
    Early.run (rv_pc% KA.fmtWrite [26]) (frame (chosen r d) (spill r st d) rest) invoke Allocation.imageBank =
      some (levelPC,frame (argument r d) (formatter (spill r st d) d) rest) := by
  have eq : ∀ j, d.top ≤ j → spill r st d j = st j := fun j hi => untouchedAt d r st j (.inr hi)
  exact invokeRun d (keepStackAt d h.first eq) (keepStackAt d h.target eq)

end M0.Runtime.Format
