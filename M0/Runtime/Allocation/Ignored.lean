import M0.Code.Advance
import M0.Runtime.Allocation.FailedStatus

/-! A usable hart contributes to ISA detection but can be skipped by
the later processor count if it has no matching device type or no hart ID. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

open Node.Property Node.Cpus

inductive WrongType (b : BootConfig) (m : Memory) (a : PAddr) : Nat → Prop where
  | compare (scan : ∀ st, Lookup.Different b (Cpus.memory st m) a key 3) : WrongType b m a 3
  | width {n : Nat} (mismatch : Ascii.idx n ≠ 3) : WrongType b m a n

inductive Ignored (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) where
  | noType (miss : Lookup.Absent b m pa dt j device 11)
  | wrong {a : PAddr} {n size : Nat} (req : Lookup.Request b m pa dt j device 11 a size)
      (nz : a ≠ 0) (text : AsStr.Value b.ram m a size n) (bad : WrongType b m a n)
  | noReg (typed : DeviceType b m pa dt j) (miss : Lookup.Absent b m pa dt j regName 3)

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}
variable {pa : PAddr} {dt : File} {j : Nat}

private theorem nextChildCall (h : Live r i) (tr : Traversal b (memory st m)) :
    program.run b.ram nextPC (frame r st m) 1 = some (KA.fdtChild,frame (toChild r) st m) ∧
      AtNext b i m (toChild r) st st := by
  have call := childCall h b.ram (Cpus.memory st m)
  exact ⟨first (k := 0) call.1 rfl,call.2,rfl,rfl,rfl,tr,Iterator.Kept.refl st⟩

private theorem Live.clearArg (h : Live r i) : Live (r.set 10 0) i :=
  ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩

private theorem absentType {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (none : read st 0x3ea8 8 = 0) :
    program.run b.ram Device.ret (frame r st m) 1 = some (nextPC,frame (r.set 10 0) st m) := by
  change program.run (Cpus.context p).bank _ _ _ = _
  rw [one Blocks.processorCount_at136]
  simp only [sites,Blocks.processorCount_at136,basic,Option.getD_some]
  rw [Ascii.restore (Cpus.context p) 10 0x3d20 0x188 (rv_next% Device.ret [1]) 0 h.stack
    (by decide) (by decide +kernel) none]
  rfl

private theorem absentReg {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (none : read st 0x3ec8 8 = 0) :
    program.run b.ram Cell.startPC (frame r st m) 1 = some (nextPC,frame (r.set 10 0) st m) := by
  change program.run (Cpus.context p).bank _ _ _ = _
  rw [one Blocks.processorCount_at158]
  simp only [sites,Blocks.processorCount_at158,basic,Option.getD_some]
  rw [Ascii.restore (Cpus.context p) 10 0x3d20 0x1a8 (rv_next% Cell.startPC [1]) 0 h.stack
    (by decide) (by decide +kernel) none]
  rfl

theorem WrongType.skip {n : Nat} (wrong : WrongType b m a n)
    (h : Live r i) (ptr : r.get 10 = a) (nz : a ≠ 0) (len : r.get 11 = Ascii.idx n) :
    ∃ k t, program.run b.ram Device.after (frame r st m) k = some (nextPC,frame t st m) ∧
      Live t i := by
  have nonzero : r.get 10 ≠ 0 := ptr.symm ▸ nz
  cases wrong with
  | width mismatch =>
    have ne : r.get 11 ≠ 3 := len.symm ▸ mismatch
    exact ⟨_,_,Device.checkWidth h nonzero (beq_eq_false_iff_ne.mpr ne) b.ram st m⟩
  | compare scan =>
    obtain ⟨test,ok⟩ := Device.check h nonzero len b.ram st m
    obtain ⟨k,z,cmp,neq⟩ := scan st
    have chk : Compare.Scan b (Cpus.memory st m) ((Device.compare r).get 10)
        ((Device.compare r).get 11) 3 k z := by
      rw [show (Device.compare r).get 10 = a from ptr]
      exact cmp
    obtain ⟨t,path,kept,raw⟩ := chk.returnTo rfl (by decide) (ret := Device.matchPC) rfl
    have tail : program.run b.ram Device.matchPC (frame t st m) 1 =
        some (nextPC,frame (t.set 10 (Compare.narrowed z)) st m) := by
      rw [one Blocks.processorCount_at150]
      simp only [sites,Blocks.processorCount_at150,basic,Option.getD_some]
      rw [core (rv_next% Device.matchPC [1]) 10 (Compare.narrowed (t.get 10 + 0#64)),BitVec.add_zero,raw]
      have take : bcond .BNE ((t.set 10 (Compare.narrowed z)).get 10)
          ((t.set 10 (Compare.narrowed z)).get 0) = true := bne_iff_ne.mpr neq
      rw [Node.branch .BNE 10 0 0x1ed0 true nextPC take]
      rfl
    have live : Live t i := ok.keep (fun d hd => kept d (by omega)) (kept 2 (by decide))
    exact ⟨_,_,transfer test (transfer path tail),live.stack,live.gp,live.count,live.cpu,live.type,
      live.fromPtr,live.toPtr,live.threshold,live.marker,live.three⟩

theorem Ignored.run (reason : Ignored b m pa dt j) (reader : Reader b.ram m pa dt)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (arg : Query r sp Device.slot device 11 Device.ret)
    (tr : Traversal b (Cpus.memory st m)) (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  cases reason with
  | noType miss =>
    obtain ⟨_,_,_,run,post,none,_,safe⟩ := Lookup.absent p reader Lookup.deviceLayout arg src miss
    have live := Lookup.live h post
    obtain ⟨call,final⟩ := nextChildCall live.clearArg (Lookup.traversal tr safe (by decide) (by decide))
    exact ⟨_,_,_,transfer run (transfer (absentType p live none) call),
      final.prepend (Iterator.Kept.outside safe)⟩
  | wrong req nz text bad =>
    obtain ⟨_,_,_,run,post,data,_,safe⟩ := Lookup.lookup p reader Lookup.deviceLayout arg src req
    have kept := Lookup.traversal tr safe (by decide) (by decide)
    obtain ⟨left,live,args⟩ := Device.found p (Lookup.live h post) data m
    obtain ⟨_,_,s,str,val⟩ := AsStr.run (Cpus.context p) args text
    have intact := fun j (hj : 0x3d20 ≤ j) => val.kept j (Or.inr hj)
    obtain ⟨_,_,skip,last⟩ := bad.skip (st := s) (m := m) (live.string val) val.ptr nz val.len
    obtain ⟨call,final⟩ := nextChildCall last (kept.stable intact)
    exact ⟨_,_,_,transfer run (transfer left (transfer str (transfer skip call))),
      final.prepend ((Iterator.Kept.outside safe).trans (Iterator.Kept.stack intact))⟩
  | noReg typed miss =>
    obtain ⟨_,_,_,head,live,q,held,source,kept⟩ := typed.query reader p h arg tr src
    obtain ⟨_,_,_,run,post,none,_,safe⟩ := Lookup.absent p reader Lookup.regLayout q source miss
    have live' := Lookup.live live post
    obtain ⟨call,final⟩ := nextChildCall live'.clearArg (Lookup.traversal held safe (by decide) (by decide))
    exact ⟨_,_,_,transfer head (transfer run (transfer (absentReg p live' none) call)),
      final.prepend (kept.trans (Iterator.Kept.outside safe))⟩

end M0.Runtime.Allocation.Processors
