import M0.Runtime.Geometry.Fill
import M0.Memory.Regions.Normalize.Buffers

/-! From the aligned records to the merger entry. Filling the 512
slots and copying the initialized buffer leave the three input rows
and saved return address intact. -/

namespace M0.Runtime.Geometry.Buffers
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize M0.Runtime.View
open M0.Runtime.Allocation

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def task := Move.Site.initialize.call

def Stable (a : PAddr) (n : Nat) :=
  apart (phys buf) 0x3000 a n ∧ apart (phys tmp) 0x3000 a n
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable apart; infer_instance

def deep : Interval := ⟨Input.Tail.deepPA.toNat,Input.Tail.deepSize⟩

theorem inside {m : Memory} {x y : Interval} (h : View.available m x) (sub : y.inside x) :
    View.available m y := by
  obtain ⟨q,hq,inc⟩ := h
  exact ⟨_,hq,Interval.trans sub inc⟩

private theorem moveSpace {m : Memory} (space : View.available m deep) : task.Space m := by
  exact ⟨inside space (by unfold Interval.inside; decide +kernel),
    inside space (by unfold Interval.inside; decide +kernel)⟩

private theorem invoke {r : RegMap} (bank : RamBank) (m : Memory) (hr : r.get 2 = sp) :
    program.run bank afterFill ⟨r,m⟩ 1 = some (Copy.entry,⟨M0.Regions.Normalize.callRegs r,m⟩) := by
  have h : program.run bank afterFill ⟨r.set 2 sp,m⟩ 1 =
      some (Copy.entry,⟨M0.Regions.Normalize.callRegs (r.set 2 sp),m⟩) := by kernel_rfl
  rw [set_known _ _ _ hr] at h
  exact h

structure Regs (r : RegMap) : Prop where
  stack : r.get 2 = sp
  output : r.get 8 = Collect.output
  dst : r.get 9 = destination
  start : r.get 10 = buf
  stop : r.get 11 = bound
  bytes : r.get 20 = 0x48
  zero : r.get 21 = 0

private theorem regs {r : RegMap} (h : Reserved.known r Alignment.finished = true) : Regs r := by
  simp only [Reserved.known,Alignment.finished,List.all_cons,List.all_nil,Bool.and_eq_true,
    checkWord_eq,bne_iff_ne,and_true] at h
  exact ⟨h.1.2,h.2.1.2,h.2.2.1.2,h.2.2.2.1.2,h.2.2.2.2.1.2,h.2.2.2.2.2.1.2,h.2.2.2.2.2.2.2⟩

private theorem ready {r q : RegMap} {b : BootConfig} (hr : Regs r) (limit : r.get 18 = b.limit)
    (stack : q.get 2 = sp) (h : Keeps (M0.Regions.Normalize.callRegs (r.set 10 bound)) q) :
    Reserved.known q (liveFor b) = true := by
  have e8 : q.get 8 = Collect.output := (h 8 (by decide)).trans hr.output
  have e9 : q.get 9 = destination := (h 9 (by decide)).trans hr.dst
  have e18 : q.get 18 = b.limit := (h 18 (by decide)).trans limit
  have e19 : q.get 19 = 0x3000 := h 19 (by decide)
  have e20 : q.get 20 = 0x48 := (h 20 (by decide)).trans hr.bytes
  have e21 : q.get 21 = 0 := (h 21 (by decide)).trans hr.zero
  have e22 : q.get 22 = tmp := h 22 (by decide)
  simp only [Reserved.known,liveFor,List.all_cons,List.all_nil,Bool.and_eq_true,checkWord_eq,
    bne_iff_ne,stack,e8,e9,e18,e19,e20,e21,e22,and_true]
  decide +kernel

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  source : Geometry.Normalize.Source b t
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

theorem run {m : Memory} {s : State} {b : BootConfig} (plan : Plan b)
    (space : View.available s.mem deep) (sep : View.separated s.mem) (h : Alignment.Result b m s) :
    ∃ t, program.run b.ram (base+0x140) s 2058 = some (afterCopy,t) ∧ Done b s.mem t := by
  have p := regs h.ready
  have mem := moveSpace space
  obtain ⟨u,fill,w⟩ := Fill.Loop.normalize.complete plan
    (Fill.Loop.normalize.contiguous mem.1) p.start p.stop
  have call := invoke (r := s.regs.set 10 bound) b.ram u p.stack
  have shape : u.map area = s.mem.map area := runShape fill
  have args : task.Args (M0.Regions.Normalize.callRegs (s.regs.set 10 bound)) := ⟨rfl,p.stack,rfl,rfl,rfl⟩
  have src : task.Space u := by unfold Move.Call.Space View.available; rw [shape]; exact mem
  obtain ⟨t,copy,stack,keeps,moved⟩ := Move.Site.initialize.run plan
    (src.cells Move.Site.initialize.valid) args
  have trace : program.run b.ram (base+0x140) s 2058 = some (afterCopy,t) :=
    transfer fill (transfer call copy)
  have shape' := runShape trace
  have bufWrite : Writes s.mem u (phys buf) 0x3000 := w
  have dstWrite : Writes u t.mem (phys tmp) 0x3000 := moved.toWrites
  refine ⟨t,trace,⟨?_,?_,ready p h.limit stack keeps,?_,?_⟩,shape',?_⟩
  · unfold View.separated; rw [shape']; exact sep
  · unfold View.available; rw [shape']
    exact inside space (by unfold Interval.inside; decide +kernel)
  · exact (keeps 3 (by decide)).trans h.gp
  · obtain ⟨ds,has,encoding⟩ := h.records
    have sub := Move.preserve (a := phys destination) (xs := ds) (n := 1536)
      bufWrite sep shape has (by decide +kernel) (by unfold apart; decide +kernel)
    have sep' : View.separated u := by unfold View.separated; rw [shape]; exact sep
    exact ⟨ds,Move.preserve dstWrite sep' (shape'.trans shape.symm) sub (by decide +kernel)
      (by unfold apart; decide +kernel),encoding⟩
  intro a n v old free
  exact dstWrite.keep (bufWrite.keep old free.1) free.2

end M0.Runtime.Geometry.Buffers
