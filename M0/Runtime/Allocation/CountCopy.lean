import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Allocation.CountCopyLoop

/-! From the return of Fdt.cpus to the first call of FdtNode.children.
All ten source words are arbitrary, including the discriminant and
padding of the final doubleword. -/

namespace M0.Runtime.Allocation.Processors.Buffer
open MachCSL LeanRV64D M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def startPC := rv_pc% KA.processorCount [25]

def initial (r : RegMap) :=
  let a := (((r.set 10 dst).set 12 80).set 11 src).set 1 (PcRel.upper (rv_next% startPC [3]) KA.memcpy)
  let b := (((a.set 1 ret).set 6 KA.memcpy).set 2 (sp-16)).set 13 16
  let c := (((b.set 13 (0-dst)).set 13 0).set 14 dst).set 11 src
  let d := (((c.set 12 80).set 15 80).set 16 0).set 13 copyEnd
  d.set 16 src

def returned (r : RegMap) :=
  (((r.set 11 (src+80)).set 12 0).set 14 copyEnd).set 2 sp

def child (r : RegMap) :=
  let a := ((returned r).set 10 (sp+0xe0)).set 11 dst
  (a.set 1 (PcRel.upper (rv_next% ret [2]) KA.fdtChild)).set 1 (rv_pc% KA.processorCount [34])

variable {b : BootConfig} {m : Memory} {r : RegMap}

theorem enter (bank : RamBank) (stack : r.get 2 = sp) (arg : r.get 8 = src) (m : Memory) :
    program.run bank startPC ⟨r,m⟩ 7 = some (copyPC,⟨initial r,m⟩) := by
  have eq : program.run bank startPC ⟨(r.set 2 sp).set 8 src,m⟩ 7 =
      some (copyPC,⟨initial ((r.set 2 sp).set 8 src),m⟩) := by kernel_rfl
  rw [set_known _ _ _ stack,set_known _ _ _ arg] at eq
  exact eq

theorem exit (bank : RamBank) (h : Regs r 10) (m : Memory) :
    program.run bank copyExit ⟨r,m⟩ 4 = some (KA.fdtChild,⟨child r,m⟩) := by
  let q := (((((r.set 1 ret).set 2 (sp - 16)).set 11 src).set 12 80).set 13 copyEnd).set 15 80
  have eq : program.run bank copyExit ⟨q,m⟩ 4 = some (KA.fdtChild,⟨child q,m⟩) := by
    unfold q
    kernel_rfl
  unfold q at eq
  rw [set_known _ _ _ h.link,set_known _ _ _ h.stack,set_known _ _ _ h.start,
    set_known _ _ _ h.size,set_known _ _ _ h.last,set_known _ _ _ h.bytes] at eq
  exact eq

structure Child (r : RegMap) : Prop where
  sp : r.get 2 = Processors.sp
  gp : bootGP r
  link : r.get 1 = (rv_pc% KA.processorCount [34])
  out : r.get 10 = Processors.sp + 0xe0
  ptr : r.get 11 = dst

theorem run {allowHigh : Bool} (p : Plan b allowHigh) (space : Work m) (hs : r.get 2 = sp)
    (gp : bootGP r) (arg : r.get 8 = src) (h : Held b m) :
    ∃ s : State, program.run b.ram startPC ⟨r,m⟩ 21 = some (KA.fdtChild,s) ∧
      Child s.regs ∧ Work s.mem ∧ Held b s.mem ∧ Moved m s.mem 10 := by
  have head := enter b.ram hs arg m
  have init : Regs (initial r) 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨q,mid,regs,keep,w⟩ := loop p space init (Nat.le_refl _)
  have last := exit b.ram regs q.mem
  have trace := transfer head (transfer (show program.run b.ram copyPC ⟨initial r,m⟩ 10 =
    some (copyExit,q) from mid) last)
  have shape := runShape trace
  refine ⟨_,trace,⟨rfl,(keep 3 (by decide)).trans gp,rfl,rfl,rfl⟩,space.transport shape,
    h.keep shape ?_,w⟩
  intro a n v hv high
  exact w.keep hv (Or.inl (Nat.le_trans (by decide +kernel) high))

end M0.Runtime.Allocation.Processors.Buffer
