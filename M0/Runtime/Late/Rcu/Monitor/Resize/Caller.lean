import M0.Runtime.Late.Rcu.Monitor.Resize.Link

/-! The earlier stores initialize the two boundary words. The payload
is recovered from memory, with no initialized-content hypotheses. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 320000

variable {s : State} {sp : PAddr} {n : BitVec 32}

def Frame (m : Memory) (sp : PAddr) : Prop :=
  ∀ off ∈ [72,80,88,96,120,128,136,144], Writable m (cell sp off)

theorem afterClear {t : State} (start : Frame t.mem (base sp))
    (stack : t.regs.get 2 = base sp) :
    ∃ x y, Ready (cleared t sp) (base sp) x y := by
  have firstWrite : Writes t.mem (first t sp).mem (phys (cell (base sp) 72)) 8 :=
    Writes.store t.mem (phys (cell (base sp) 72)) 8 0
  have lastWrite : Writes (first t sp).mem (cleared t sp).mem
      (phys (cell (base sp) 96)) 8 := Writes.store (first t sp).mem (phys (cell (base sp) 96)) 8 0
  have slots : Frame (cleared t sp).mem (base sp) :=
    fun _ hit => afterWrite lastWrite (afterWrite firstWrite (start _ hit))
  obtain ⟨x,lo⟩ := (slots 80 (by decide)).word
  obtain ⟨y,hi⟩ := (slots 88 (by decide)).word
  have len := start 72 (by decide)
  have cap := afterWrite firstWrite (start 96 (by decide))
  refine ⟨x,y,stack,slots,lastWrite.keep (Allocation.same len.word 0) ?_,lo,hi,
    Allocation.same cap.word 0⟩
  exact before (d := 24) len (by rw [cell,cell,BitVec.add_assoc]; rfl) (by decide) (by decide)

theorem fromFrame (h : Frame s.mem (base sp)) (n : BitVec 32) :
    ∃ x y, Ready (Monitor.result s sp n) (base sp) x y := by
  obtain ⟨a,b,c⟩ := savedWrites s sp
  exact afterClear (sp := sp) (t := sized (entered s sp) n)
    (fun _ hit => afterWrite c (afterWrite b (afterWrite a (h _ hit)))) rfl

theorem fromInline (h : Frame s.mem (base sp)) (small : n.toNat ≤ 128) :
    ∃ x y, Ready (finish s sp n) (base sp) x y := by
  rw [finish,outState,ite_eq_left small]
  exact fromFrame (s := input s) (sp := sp) h n

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem enterResize [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (h : Frame s.mem (base sp)) (small : n.toNat ≤ 128) :
    ∃ t x y, Post (finish s sp n) t (base sp) x y ∧
      (t.regs.get 11).toNat = (n.toNat + 63) / 64 ∧
      Binary.path phys K cpu c (stop n) ((finish s sp n).own cpu) rows KA.monitorResize (t.own cpu) := by
  obtain ⟨x,y,ready⟩ := fromInline (s := s) (sp := sp) h small
  refine ⟨result (finish s sp n) (base sp) x y,x,y,ready.post,?_,?_⟩
  · rw [ready.post.size]
    exact (capacityAtExit s sp n).1
  rw [stop,ite_eq_left small]
  exact valid (s := finish s sp n) (sp := base sp) (x := x) (y := y) hc a ready

end M0.Runtime.Late.Rcu.Monitor.Resize
