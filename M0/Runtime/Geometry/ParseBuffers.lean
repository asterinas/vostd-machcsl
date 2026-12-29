import M0.Code.Advance
import M0.Runtime.Geometry.Parse

/-! Use the same record initialization and memcpy rules at the first
call site. Here the source crosses the split at the bottom of the
parser's initial stack. The proof checks each doubleword against one
of the available intervals and never assumes a larger spanning load. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Parse
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def task := Move.Site.parse.call
def Outside (a : PAddr) (n : Nat) := Stable a n ∧
  apart (phys Regions.source) 0x3000 a n ∧ apart (phys destination) 0x3000 a n
instance (a : PAddr) (n : Nat) : Decidable (Outside a n) := by unfold Outside; infer_instance

private theorem sourceWords {m : Memory} (lo : View.available m Buffers.deep)
    (hi : View.available m Geometry.Normalize.high) : Fill.Loop.parse.Space m := by
  intro i bound
  have window := Fill.Loop.parse.window.top
  have addr : (Fill.Loop.parse.cell i).toNat = (phys Regions.source).toNat + 8 * i :=
    wordAt_eq (a := phys Regions.source) (by change (phys Regions.source).toNat + 0x3000 < 2^64 at window; omega)
  have frame : Buffers.deep.start ≤ (phys Regions.source).toNat ∧
      Buffers.deep.start + Buffers.deep.len = Geometry.Normalize.high.start ∧
      (phys Regions.source).toNat + 0x3000 ≤ Geometry.Normalize.high.start + Geometry.Normalize.high.len ∧
      (phys Regions.source).toNat % 8 = 0 ∧ Geometry.Normalize.high.start % 8 = 0 := by decide +kernel
  by_cases h : (Fill.Loop.parse.cell i).toNat < Geometry.Normalize.high.start
  · apply hasInside lo
    simp only [Interval.inside]
    omega
  apply hasInside hi
  simp only [Interval.inside]
  omega

private theorem cells {m : Memory} (lo : View.available m Buffers.deep)
    (hi : View.available m Geometry.Normalize.high) : task.Cells m := by
  intro i bound
  have hd : View.available m ⟨task.target.toNat,task.bytes⟩ :=
    Buffers.inside lo (by unfold Interval.inside; decide +kernel)
  have addr := (Move.Call.offsets (c := task) Move.Site.parse.valid bound).1
  refine ⟨sourceWords lo hi i bound,hasInside hd ?_⟩
  simp only [Interval.inside,Move.Call.bytes]
  omega

private theorem invoke {r : RegMap} (bank : RamBank) (m : Memory) (hr : r.get 2 = frameSP) :
    program.run bank (rv_next% entry [32]) ⟨r,m⟩ 1 = some (Copy.entry,⟨Regions.callRegs r,m⟩) := by
  have h : program.run bank (rv_next% entry [32]) ⟨r.set 2 frameSP,m⟩ 1 =
      some (Copy.entry,⟨Regions.callRegs (r.set 2 frameSP),m⟩) := by kernel_rfl
  rw [set_known _ _ _ hr] at h
  exact h

structure Ready (b : BootConfig) (r : RegMap) : Prop where
  stack : r.get 2 = frameSP
  addr : r.get 8 = b.dtb
  output : r.get 9 = Collect.output
  dtb : r.get 19 = b.dtb
  bytes : r.get 20 = 0x3000
  iter : r.get 22 = frameSP+0x3020
  dst : r.get 24 = destination
  gp : bootGP r

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  ready : Ready b t.regs
  links : Return.Links t.mem
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Outside a n → Report.Word t.mem a n v

theorem run {b : BootConfig} {s : State} (p : Plan b allowHigh) (h : Source b s) :
    ∃ t, program.run b.ram entry s 2059 = some (Regions.returnPC,t) ∧ Done b s.mem t := by
  obtain ⟨u,head,fr⟩ := enter p h
  have lo : View.available u.mem Buffers.deep := by unfold View.available; rw [fr.shape]; exact h.lo
  have hi : View.available u.mem Geometry.Normalize.high := by unfold View.available; rw [fr.shape]; exact h.hi
  have pre := fr.prepared
  simp only [Reserved.known,prepared,List.all_cons,List.all_nil,Bool.and_eq_true,
    checkWord_eq,bne_iff_ne,and_true] at pre
  obtain ⟨⟨_,hs⟩,⟨_,h9⟩,⟨_,h10⟩,⟨_,h11⟩,_,h22⟩ := pre
  obtain ⟨v,fill,w⟩ := Fill.Loop.parse.complete p (sourceWords lo hi) h10 h11
  have call := invoke (r := u.regs.set 10 Regions.limit) b.ram v hs
  have args : task.Args (Regions.callRegs (u.regs.set 10 Regions.limit)) := ⟨rfl,hs,rfl,rfl,rfl⟩
  have mem : task.Cells v := fun i hi' =>
    let h := cells lo hi i hi'
    ⟨w.has h.1,w.has h.2⟩
  obtain ⟨t,copy,stack,k,moved⟩ := Move.Site.parse.run p mem args
  have trace : program.run b.ram entry s 2059 = some (Regions.returnPC,t) :=
    Allocation.transfer head (Allocation.transfer fill (Allocation.transfer call copy))
  have stable {a n v} (old : Report.Word u.mem a n v)
      (x : apart (phys Regions.source) 0x3000 a n) (y : apart (phys destination) 0x3000 a n) :
      Report.Word t.mem a n v := moved.keep (w.keep old x) y
  refine ⟨t,trace,⟨stack,(k 8 (by decide)).trans fr.dtb,(k 9 (by decide)).trans h9,
    (k 19 (by decide)).trans fr.dtb19,k 20 (by decide),(k 22 (by decide)).trans h22,
    k 24 (by decide),(k 3 (by decide)).trans fr.gp⟩,?_,runShape trace,?_⟩
  · exact ⟨stable fr.links.ra (by decide +kernel) (by decide +kernel),
      stable fr.links.info (by decide +kernel) (by decide +kernel),
      stable fr.links.flag (by decide +kernel) (by decide +kernel),
      stable fr.links.tail (by decide +kernel) (by decide +kernel)⟩
  intro a n v old free
  exact stable (fr.keep old free.1) free.2.1 free.2.2

end M0.Runtime.Geometry.Parse
