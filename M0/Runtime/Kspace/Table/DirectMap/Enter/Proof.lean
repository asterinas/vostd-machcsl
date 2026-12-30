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

variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {page live : Page} {guard : Depth} {m n : Memory}

def stagedFor (s : State) (d : Nat) (limit pa : PAddr) (page : Page) (guard : Depth) : State :=
  scaledAt (checkedAt (opened (pushed s d) d limit pa) page guard) page

def shiftedFor (s : State) (d : Nat) (limit pa : PAddr) (page : Page) (guard : Depth) :=
  (stagedFor s d limit pa page guard).set 11 page.word

def finalFor (s : State) (d : Nat) (limit pa : PAddr) (page live : Page) (guard : Depth) :=
  resultFor (maskedAt (shiftedFor s d limit pa page guard) page) d limit pa live

theorem enterRunFor (h : ReadyFor s d limit pa page live guard) :
    Early.run entry s prefixSites imageBank = some (shiftPC,stagedFor s d limit pa page guard) := by
  have obj := h.fieldsAfter h.pushFrameEdits
  have request := h.requestAfter h.pushFrameEdits
  have bounds := boundsRunFor (s := pushed s d) h.forward obj request h.cursor h.arg
  have level := levelRunFor (s := opened (pushed s d) d limit pa) obj request h.bound rfl rfl
  have scale := factorRunAt (s := checkedAt (opened (pushed s d) d limit pa) page guard)
    (page := page) rfl
  exact Early.run_chain (pushRunFor h) (Early.run_chain (Early.run_chain bounds level) scale)

theorem finishRunFor (h : ReadyFor s d limit pa page live guard) :
    Early.run maskPC (shiftedFor s d limit pa page guard) suffixSites imageBank =
      some (targetFor live page,finalFor s d limit pa page live guard) := by
  have obj := h.fieldsAfter h.pushFrameEdits
  have space : Walk.StackSpace (pushed s d).mem := fun ok => h.pushEdits.has (h.space ok)
  have aligned : (page.word + (-1)) &&& direct pa = 0 := by
    have eq := page.low (direct pa)
    rw [(Page.fits_iff.mp h.fit).2.2] at eq
    exact BitVec.eq_of_toNat_eq eq
  have pick := maskRunAt (s := shiftedFor s d limit pa page guard) (page := page) rfl rfl aligned
  have finish := checkRunFor (s := maskedAt (shiftedFor s d limit pa page guard) page) (page := page)
    h.origin.1 space rfl obj rfl h.room h.fit.1 h.origin.2 rfl rfl rfl rfl rfl
  exact Early.run_chain pick finish

theorem postFor (h : ReadyFor s d limit pa page live guard) :
    PostFor s (finalFor s d limit pa page live guard) d limit pa page live guard := by
  have last := Writes.store (pushed s d).mem (physical (sp d)) 8 0
  have edits : Writes s.mem (finalFor s d limit pa page live guard).mem (physical (sp d)) 160 :=
    h.pushFrameEdits.trans (last.widen (by omega) (by omega))
  have slot := h.origin.1
  have zero : Read imageBank (finalFor s d limit pa page live guard).mem (sp d) 8 0 :=
    ⟨slot.1,same (h.pushEdits.has (h.space slot.2)) 0⟩
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,h.fieldsAfter edits,
    h.requestAfter edits,h.saved last,zero,fun ok => edits.has (h.space ok),
    ⟨_,h.pushEdits,last⟩,edits⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨k₂,k₈,k₉,k₁₀,k₁₁,k₁₂,k₁₃,k₁₄,k₂₀,k₂₁,k₂₂⟩ := hk
  simp only [finalFor,resultFor,maskedAt,shiftedFor,stagedFor,scaledAt,checkedAt,opened,pushed,State.set,
    RegMap.get,RegMap.set,ite_eq_right k₂,ite_eq_right k₈,ite_eq_right k₉,ite_eq_right k₁₀,
    ite_eq_right k₁₁,ite_eq_right k₁₂,ite_eq_right k₁₃,ite_eq_right k₁₄,ite_eq_right k₂₀,
    ite_eq_right k₂₁,ite_eq_right k₂₂]

abbrev staged (s : State) (d : Nat) (limit pa : PAddr) (page : Page := .large (first limit)) :=
  stagedFor s d limit pa page (first limit)

abbrev shifted (s : State) (d : Nat) (limit pa : PAddr) (page : Page := .large (first limit)) :=
  shiftedFor s d limit pa page (first limit)

abbrev finalState (s : State) (d : Nat) (limit pa : PAddr) (page : Page := .large (first limit)) :=
  finalFor s d limit pa page (.large (first limit)) (first limit)

theorem enterRunAt (h : Ready s a d limit pa page) :
    Early.run entry s prefixSites imageBank = some (shiftPC,staged s d limit pa page) :=
  enterRunFor h.toReadyFor

theorem finishRunAt (h : Ready s a d limit pa page) :
    Early.run maskPC (shifted s d limit pa page) suffixSites imageBank =
      some (target limit page,finalState s d limit pa page) :=
  finishRunFor h.toReadyFor

theorem PostFor.initial
    (out : PostFor s t d limit pa page (.large (first limit)) (first limit))
    (h : Ready s a d limit pa page) : PostAt s t a d limit pa page :=
  ⟨out.cursor,out.tag,out.current.trans (firstTag limit),out.factor,out.bias,out.stack,out.arg,
    out.start,out.size,out.keeps,h.objectAfter out.writes,out.request,out.saved,out.aligned,
    out.space,out.edits,out.writes⟩

theorem postAt (h : Ready s a d limit pa page) :
    PostAt s (finalState s d limit pa page) a d limit pa page :=
  (postFor h.toReadyFor).initial h

theorem enterRun (h : Ready s a d limit pa) :
    Early.run entry s prefixSites imageBank = some (shiftPC,staged s d limit pa) :=
  enterRunAt h

theorem finishRun (h : Ready s a d limit pa) :
    Early.run maskPC (shifted s d limit pa) suffixSites imageBank =
      some (exitPC,finalState s d limit pa) := by
  rw [← target_same limit]
  exact finishRunAt h

theorem post (h : Ready s a d limit pa) : Post s (finalState s d limit pa) a d limit pa :=
  postAt h

end M0.Runtime.Kspace.Table.DirectMap.Enter
