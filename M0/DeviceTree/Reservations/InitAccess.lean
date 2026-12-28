import M0.DeviceTree.Reservations.ReserveFrame

/-! Add the FDT Once byte to the deep stack and descriptor view. Only
the final initramfs call needs this load. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Reserve
open Geometry M0.Rust.PostFdt View Allocation Discover
local instance : Stack.Window := Stack.Window.deep

def flagSlot : Span := Metadata.slot oncePA 4 2
def extra (img : Image) (pa : PAddr) (dt : File) := flagSlot :: tail img pa dt

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image} {st : Bytes} {m : Memory}

theorem extended (hi : Input.Tail.apPA.toNat ≤ pa.toNat) :
    View.separated (bytes st (extra img pa dt)) := by
  have above : globalPA.toNat+56 ≤ pa.toNat :=
    Nat.le_trans (show globalPA.toNat+56 ≤ Input.Tail.apPA.toNat by decide +kernel) hi
  obtain ⟨lo,sep⟩ := separated_cons.mp (Discover.separated img dt st above)
  rw [bytes,extra,separated_cons,separated_cons]
  refine ⟨?_,?_,sep⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl|h
    · change (area (span (fun _ => 0))).apart (area flagSlot)
      decide +kernel
    exact lo d h
  intro d hd
  simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact Or.inl (Nat.le_trans (show oncePA.toNat+4 ≤ Input.Tail.apPA.toNat by decide +kernel) hi)
  · change apart oncePA 4 initRoPA initRoSize
    decide +kernel
  change apart oncePA 4 globalPA 56
  decide +kernel

theorem embed {m : Memory} (hi : Input.Tail.apPA.toNat ≤ pa.toNat)
    (sep : View.separated m) (old : View.simulation.rel (bytes st (tail img pa dt)) m)
    (flag : Report.Word m oncePA 4 2) :
    View.simulation.rel (bytes st (extra img pa dt)) m := by
  refine View.relate (extended hi) sep ?_
  intro d hd
  rcases List.mem_cons.mp hd with rfl|h
  · exact liftSpan old ⟨_,List.mem_cons_self,Subspan.refl _⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact Metadata.extract flag
  exact liftSpan old ⟨_,List.mem_cons_of_mem _ h,Subspan.refl _⟩

theorem restrict (hi : globalPA.toNat+56 ≤ pa.toNat)
    (h : View.simulation.rel (bytes st (extra img pa dt)) m) :
    View.simulation.rel (bytes st (tail img pa dt)) m := by
  refine View.relate (Discover.separated img dt st hi) h.2.1 ?_
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hd
  · exact liftSpan h ⟨_,List.mem_cons_self,Subspan.refl _⟩
  exact liftSpan h ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd),Subspan.refl _⟩

theorem safe {a : PAddr} {n : Nat} (hi : Input.Tail.apPA.toNat ≤ pa.toNat)
    (h : Safe a n) : View.outside (bytes st (extra img pa dt)) a n := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact h.1.1
  rcases List.mem_cons.mp hq with rfl|hq
  · exact h.2
  exact outsideTail (img := img) (dt := dt) (st := st) hi h.1 q (List.mem_cons_of_mem _ hq)

theorem top [platform : Board] {i : Input machine dt pa fw} (ok : i.tailOK img = true) :
    Input.Tail.apPA.toNat ≤ pa.toNat := by
  simp only [Input.tailOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Nat.le_trans (Nat.le_add_right _ _) ok.2

theorem access [platform : Board] (i : Input machine dt pa fw)
    (p : Plan i.config allowHigh) (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (hn : Node.NoLeadingNop dt) {e : Env} (base : e.base = location pa 0) :
    Access e (initData img dt) i.config.ram (extra img pa dt) := by
  have prev := Discover.access (img := img) i p ok mapped hn base
  have rel (s : Bytes) : View.simulation.rel (bytes s (tail img pa dt)) (bytes s (extra img pa dt)) :=
    restrict (Discover.above ok) (View.relate (extended (top ok)) (extended (top ok)) (Submem.refl _))
  refine ⟨?_,prev.inside,?_,?_⟩
  · intro s a op v hit
    have prior (h : Enter.extra dt a op = some v) :
        legal a op.width i.config.ram = true ∧
          ∃ w, Report.Word (bytes s (extra img pa dt)) (physical a) op.width w ∧ op.extend w = v.eval e := by
      obtain ⟨legal,w,hv,val⟩ := prev.extra s a op v h
      exact ⟨legal,w,View.simulation.word (rel s) hv,val⟩
    change Args.extra dt a op = some v at hit
    cases op <;> try exact prior hit
    rw [Args.extra] at hit
    split at hit
    case isFalse => contradiction
    subst a
    cases hit
    have flag : hasSpan (bytes s (extra img pa dt)) flagSlot :=
      ⟨_,List.mem_of_getElem? (i := 1) rfl,Subspan.refl _⟩
    refine ⟨p.legal (KA.logLevel+0x58) 1,2,?_,rfl⟩
    exact (View.field (extended (top ok)) flag
      (a := oncePA) (n := 1) (x := 2) (by decide +kernel)).mpr (by decide +kernel)
  · intro s k n check
    obtain ⟨legal,hit⟩ := prev.text s k n check
    exact ⟨legal,View.simulation.word (rel s) hit⟩
  intro s a n miss hit
  exact View.simulation.word (rel s) (prev.ro s a n miss hit)

end Reserve

end M0.Runtime.Reloc
