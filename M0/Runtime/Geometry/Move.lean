import M0.Runtime.Geometry.MoveLoop
import M0.Runtime.Init.Publish.Rows

/-! Four calls used by the memory region parser. Each prologue and
epilogue is evaluated at its actual call site. The repeated copy loop
and its byte-preservation property are shared across all calls. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Move
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Allocation
open M0.Regions M0.Regions.Normalize

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

inductive Site where
  | parse | initialize | result | publish

def Site.call : Site → Call
  | .parse => ⟨Regions.source,destination,1536,frameSP,Regions.returnPC⟩
  | .initialize => ⟨buf,tmp,1536,sp,afterCopy⟩
  | .result => ⟨tmp,Collect.output,1537,sp,afterMerge⟩
  | .publish => ⟨Copy.infoSrc,Copy.infoDst,1550,Publish.stack,Copy.infoRet⟩

theorem Site.valid (p : Site) : p.call.Valid := by cases p <;> decide +kernel

namespace Call
structure Args (c : Call) (r : RegMap) : Prop where
  link : r.get 1 = c.link
  stack : r.get 2 = c.stack
  dest : r.get 10 = c.dst
  src : r.get 11 = c.src
  bytes : r.get 12 = c.size

def known (c : Call) (r : RegMap) :=
  ((((r.set 1 c.link).set 2 c.stack).set 10 c.dst).set 11 c.src).set 12 c.size

def initial (c : Call) (r : RegMap) :=
  let a := (((r.set 6 KA.memcpy).set 2 (c.stack-16)).set 13 16)
  let b := (((a.set 13 (0-c.dst)).set 13 0).set 14 c.dst).set 11 c.src
  let d := (((b.set 12 c.size).set 15 c.size).set 16 0).set 13 c.stop
  d.set 16 c.src

def knownExit (c : Call) (r : RegMap) :=
  (((((r.set 1 c.link).set 2 (c.stack-16)).set 11 c.src).set 12 c.size).set 13 c.stop).set 15 c.size

def returned (c : Call) (r : RegMap) :=
  (((r.set 11 (c.src+c.size)).set 12 0).set 14 c.stop).set 2 c.stack

theorem start (c : Call) {r : RegMap} (h : Args c r) : Regs c (c.initial r) 0 := by
  refine ⟨h.link,rfl,rfl,rfl,rfl,?_,rfl,?_⟩
  · change c.dst = wordAt c.dst 0
    simp [wordAt]
  change c.src = wordAt c.src 0
  simp [wordAt]

theorem preserves (c : Call) (r : RegMap) : Keeps r (c.initial r) ∧ Keeps r (c.returned r) := by
  constructor
  all_goals
    intro i hi
    have diff (k : Reg) (hk : k.toNat < 3 ∨ k.toNat = 6 ∨ 10 ≤ k.toNat ∧ k.toNat < 18) :
        i ≠ k := by intro e; subst i; omega
    simp only [initial,returned,RegMap.get,RegMap.set]
    repeat' rw [ite_eq_right (diff _ (by decide +kernel))]

end Call

namespace Site
variable {r : RegMap} {m : Memory} {b : BootConfig}

theorem enter (p : Site) (bank : RamBank) (m : Memory) (h : p.call.Args r) :
    program.run bank Copy.entry ⟨r,m⟩ 6 = some (copyPC,⟨p.call.initial r,m⟩) := by
  have eq : program.run bank Copy.entry ⟨p.call.known r,m⟩ 6 =
      some (copyPC,⟨p.call.initial (p.call.known r),m⟩) := by
    cases p <;> kernel_rfl
  unfold Call.known at eq
  rw [set_known _ _ _ h.link,set_known _ _ _ h.stack,set_known _ _ _ h.dest,
    set_known _ _ _ h.src,set_known _ _ _ h.bytes] at eq
  exact eq

theorem exit (p : Site) (bank : RamBank) (m : Memory) (h : p.call.Regs r p.call.count) :
    program.run bank copyExit ⟨r,m⟩ 3 = some (p.call.link,⟨p.call.returned r,m⟩) := by
  have eq : program.run bank copyExit ⟨p.call.knownExit r,m⟩ 3 =
      some (p.call.link,⟨p.call.returned (p.call.knownExit r),m⟩) := by
    cases p <;> kernel_rfl
  unfold Call.knownExit at eq
  rw [set_known _ _ _ h.link,set_known _ _ _ h.stack,set_known _ _ _ h.start,
    set_known _ _ _ h.size,set_known _ _ _ h.last,set_known _ _ _ h.bytes] at eq
  exact eq

theorem run (p : Site) (plan : Plan b allowHigh) (space : p.call.Cells m) (h : p.call.Args r) :
    ∃ t : State, program.run b.ram Copy.entry ⟨r,m⟩ (6+p.call.count+3) = some (p.call.link,t) ∧
      t.regs.get 2 = p.call.stack ∧ Keeps r t.regs ∧ p.call.Moved m t.mem p.call.count := by
  obtain ⟨u,mid,regs,keep,moved⟩ := Call.loop plan p.valid space (p.call.start h) (Nat.le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl _)] at mid
  have trace := transfer (transfer (p.enter b.ram m h) mid) (p.exit b.ram u.mem regs)
  exact ⟨_,trace,rfl,((p.call.preserves r).1.trans keep).trans (p.call.preserves u.regs).2,moved⟩

end Site
end M0.Runtime.Geometry.Move
