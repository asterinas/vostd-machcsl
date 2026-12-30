import M0.Runtime.Kspace.Table.DirectMap.Enter.Check

/-! The only instruction between the two straight-line runs is the
data-dependent register shift. Its precondition and result use the
same level arithmetic as the depth-first lock traversal. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {m n : Memory}

def staged (s : State) (d : Nat) (limit pa : PAddr) : State :=
  scaled (checked (opened (pushed s d) d limit pa) (first limit)) (first limit)

def shifted (s : State) (d : Nat) (limit pa : PAddr) :=
  (staged s d limit pa).set 11 (first limit).word

def finalState (s : State) (d : Nat) (limit pa : PAddr) :=
  result (masked (shifted s d limit pa) (first limit)) d limit pa

theorem enterRun (h : Ready s a d limit pa) :
    Early.run entry s prefixSites imageBank = some (shiftPC,staged s d limit pa) := by
  have obj := h.objectAfter h.pushFrameEdits
  have request := h.requestAfter h.pushFrameEdits
  have bounds := boundsRun (s := pushed s d) h.forward obj request h.cursor h.arg
  have level := levelRun (s := opened (pushed s d) d limit pa) obj request rfl rfl
  have scale := factorRun (s := checked (opened (pushed s d) d limit pa) (first limit))
    (l := first limit) rfl
  exact Early.run_chain (pushRun h) (Early.run_chain (Early.run_chain bounds level) scale)

theorem finishRun (h : Ready s a d limit pa) :
    Early.run maskPC (shifted s d limit pa) suffixSites imageBank =
      some (exitPC,finalState s d limit pa) := by
  have obj := h.objectAfter h.pushFrameEdits
  have space : Walk.StackSpace (pushed s d).mem := fun ok => h.pushEdits.has (h.space ok)
  have aligned : ((first limit).word + (-1)) &&& direct pa = 0 := by
    have eq := (Page.large (first limit)).low (direct pa)
    rw [(Page.fits_iff.mp h.fit).2.2] at eq
    exact BitVec.eq_of_toNat_eq eq
  have pick := maskRun (s := shifted s d limit pa) (l := first limit) rfl rfl aligned
  have finish := checkRun (s := masked (shifted s d limit pa) (first limit))
    h.origin.1 space rfl obj rfl h.room h.fit.1 h.origin.2 rfl rfl rfl rfl rfl
  exact Early.run_chain pick finish

theorem post (h : Ready s a d limit pa) : Post s (finalState s d limit pa) a d limit pa := by
  have last := Writes.store (pushed s d).mem (physical (sp d)) 8 0
  have edits : Writes s.mem (finalState s d limit pa).mem (physical (sp d)) 160 :=
    h.pushFrameEdits.trans (last.widen (by omega) (by omega))
  have slot := h.origin.1
  have zero : Read imageBank (finalState s d limit pa).mem (sp d) 8 0 :=
    ⟨slot.1,same (h.pushEdits.has (h.space slot.2)) 0⟩
  refine ⟨rfl,firstTag limit,rfl,rfl,rfl,rfl,rfl,rfl,?_,h.objectAfter edits,
    h.requestAfter edits,h.saved last,zero,fun ok => edits.has (h.space ok),
    ⟨_,h.pushEdits,last⟩,edits⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨k₂,k₈,k₉,k₁₀,k₁₁,k₁₂,k₁₃,k₁₄,k₂₀,k₂₁,k₂₂⟩ := hk
  simp only [finalState,result,masked,shifted,staged,scaled,checked,opened,pushed,State.set,
    RegMap.get,RegMap.set,ite_eq_right k₂,ite_eq_right k₈,ite_eq_right k₉,ite_eq_right k₁₀,
    ite_eq_right k₁₁,ite_eq_right k₁₂,ite_eq_right k₁₃,ite_eq_right k₁₄,ite_eq_right k₂₀,
    ite_eq_right k₂₁,ite_eq_right k₂₂]

end M0.Runtime.Kspace.Table.DirectMap.Enter
