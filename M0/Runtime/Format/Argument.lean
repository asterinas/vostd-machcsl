import M0.Runtime.Format.Rules

/-! Interpret the first formatting tag, select the first argument,
and call its formatter through the pointer stored by write_log. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

def tagged (r : RegMap) :=
  let s := (((regs r).set 20 0xc0).set 23 0).set 21 writerPC
  (((s.set 22 0x80).set 10 0x60000000).set 24 0xc0).set 25 0x60000020

def chosen (r : RegMap) :=
  ((tagged r).set 10 0xc000000000000000).set 19 (formatString + 1)

def argument (r : RegMap) :=
  let s := ((chosen r).set 10 0).set 11 (logSP + 0x28)
  (((s.set 10 (logSP+15)).set 12 levelPC).set 11 localSP).set 1 (KA.fmtWrite+0x5c)

def formatter (xs : Bytes) :=
  write (write (write xs 0x3d10 8 (KA.serialPort+2)) 0x3d18 8 vtable) 0x3d20 8 0x60000020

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

theorem tagRun (data : Tables img) (ro : ReadOnly img (Node.Cpus.memory st rest))
    (arg : r.get 12 = formatString) :
    Early.run tagPC (frame (regs r) st rest) tags Allocation.imageBank =
      some (KA.fmtWrite + 0x6c,frame (tagged r) st rest) := by
  have step : Early.run tagPC (frame (regs (r.set 12 formatString)) st rest) tags Allocation.imageBank =
      some (KA.fmtWrite + 0x6c,frame (tagged (r.set 12 formatString)) st rest) := by
    unfold tags
    rw [load .lbu 20 12 0 formatString (KA.fmtWrite+0x2a) (data.tag.word ro),
      skip (KA.fmtWrite+0x2e),Node.core (KA.fmtWrite+0x30) 23 0,
      load .ld 21 9 24 (vtable+24) (KA.fmtWrite+0x34) (data.writer.word ro)]
    kernel_rfl
  rw [set_known _ _ _ arg] at step
  exact step

theorem chooseRun (arg : r.get 12 = formatString) :
    Early.run (KA.fmtWrite + 0x6c) (frame (tagged r) st rest) choose Allocation.imageBank =
      some (KA.fmtWrite + 0x46,frame (chosen r) st rest) := by
  have step : Early.run (KA.fmtWrite + 0x6c) (frame (tagged (r.set 12 formatString)) st rest)
      choose Allocation.imageBank =
      some (KA.fmtWrite + 0x46,frame (chosen (r.set 12 formatString)) st rest) := by kernel_rfl
  rw [set_known _ _ _ arg] at step
  exact step

theorem invokeRun
    (first : Report.Word (Node.Cpus.memory st rest) (physical (logSP+0x28)) 8 (logSP+15))
    (target : Report.Word (Node.Cpus.memory st rest) (physical (logSP+0x30)) 8 levelPC) :
    Early.run (KA.fmtWrite+0x46) (frame (chosen r) st rest) invoke Allocation.imageBank =
      some (levelPC,frame (argument r) (formatter st) rest) := by
  unfold invoke
  rw [Node.core (KA.fmtWrite+0x4a) 10 0,Node.core (KA.fmtWrite+0x4e) 11 (logSP+0x28),
      load .ld 10 11 0 (logSP+0x28) (KA.fmtWrite+0x50) first,
      load .ld 12 11 8 (logSP+0x30) (KA.fmtWrite+0x52) target,
      save localSP 18 0 (KA.fmtWrite+0x54) 0x3d10,
      save localSP 9 8 (KA.fmtWrite+0x56) 0x3d18,
      save localSP 25 16 (KA.fmtWrite+0x58) 0x3d20]
  kernel_rfl

theorem keepStack {a : PAddr} {n : Nat} {v : BitVec (8*n)} {xs : Bytes}
    (h : Report.Word (Node.Cpus.memory st rest) a n v)
    (eq : ∀ j, 0x3d80 ≤ j → xs j = st j)
    (lo : Report.log.toNat ≤ a.toNat := by decide +kernel) :
    Report.Word (Node.Cpus.memory xs rest) a n v := by
  let old := Span.mk initStackPA initStackSize st
  let new := Span.mk initStackPA initStackSize xs
  by_cases hit : old.covers a n = true
  · apply (Allocation.head_word (s := new) hit).mpr
    refine Eq.trans ?_ ((Allocation.head_word (s := old) hit).mp h)
    apply Allocation.read_ext
    intro j _
    have pos : initStackPA.toNat + 0x3d80 = Report.log.toNat := by decide +kernel
    apply eq
    change 0x3d80 ≤ a.toNat - initStackPA.toNat + j
    omega
  exact (Allocation.cons_word (s := new) hit).mpr ((Allocation.cons_word (s := old) hit).mp h)

theorem invokeFromStack (r : RegMap) (h : Report.Stack b (Node.Cpus.memory st rest)) :
    Early.run (KA.fmtWrite+0x46) (frame (chosen r) (spill r st) rest) invoke Allocation.imageBank =
      some (levelPC,frame (argument r) (formatter (spill r st)) rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,first,target,_⟩ := h
  have eq : ∀ j, 0x3d80 ≤ j → spill r st j = st j := fun j hi => untouched r st j (.inr hi)
  exact invokeRun (keepStack first eq) (keepStack target eq)

end M0.Runtime.Format
