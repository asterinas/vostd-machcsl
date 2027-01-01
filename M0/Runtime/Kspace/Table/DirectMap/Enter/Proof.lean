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

variable {exec : Bool}
variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {page live : Page} {guard : Depth} {m n : Memory}

variable {va last : PAddr} {guardLevel : Page}

def stagedCursor (s : State) (d : Nat) (va last : PAddr) (page : Page) (guardLevel : Page) : State :=
  scaledAt (checkedCursor (openedCursor (pushed s d) d va last) page guardLevel) page

def shiftedCursor (s : State) (d : Nat) (va last : PAddr) (page : Page) (guardLevel : Page) :=
  (stagedCursor s d va last page guardLevel).set 11 page.word

def finalCursor (s : State) (d : Nat) (va last : PAddr) (page live : Page) (guardLevel : Page) :=
  cursorResult (maskedAt (shiftedCursor s d va last page guardLevel) page) d (last - va) live

theorem enterCursor (h : CursorInput s d pa va last page live guardLevel exec) :
    Early.run entry s prefixSites imageBank = some (shiftPC,stagedCursor s d va last page guardLevel) := by
  have obj := h.fieldsAfter h.pushFrameEdits
  have request := h.requestAfter h.pushFrameEdits
  have bounds := boundsCursor (s := pushed s d) h.forward obj request h.cursor h.arg
  have level := levelCursor (s := openedCursor (pushed s d) d va last) obj request h.bound rfl rfl
  have scale := factorRunAt (s := checkedCursor (openedCursor (pushed s d) d va last) page guardLevel)
    (page := page) rfl
  exact Early.run_chain (pushCursor h) (Early.run_chain (Early.run_chain bounds level) scale)

theorem finishCursor (h : CursorInput s d pa va last page live guardLevel exec) :
    Early.run maskPC (shiftedCursor s d va last page guardLevel) suffixSites imageBank =
      some (targetFor live page,finalCursor s d va last page live guardLevel) := by
  have obj := h.fieldsAfter h.pushFrameEdits
  have space : Walk.StackSpace (pushed s d).mem := fun ok => h.pushEdits.has (h.space ok)
  have aligned : (page.word + (-1)) &&& va = 0 := by
    have eq := page.low va
    rw [(Page.fits_iff.mp h.fit).2.2] at eq
    exact BitVec.eq_of_toNat_eq eq
  have pick := maskCursor (s := shiftedCursor s d va last page guardLevel) (page := page) rfl rfl aligned
  have finish := checkCursor (s := maskedAt (shiftedCursor s d va last page guardLevel) page) (page := page)
    h.origin.1 space rfl obj rfl h.room h.fit.1 h.origin.2 rfl rfl rfl rfl rfl
  exact Early.run_chain pick finish

theorem postCursor (h : CursorInput s d pa va last page live guardLevel exec) :
    CursorPost s (finalCursor s d va last page live guardLevel) d pa va last page live guardLevel exec := by
  have alignment := Writes.store (pushed s d).mem (physical (sp d)) 8 0
  have edits : Writes s.mem (finalCursor s d va last page live guardLevel).mem (physical (sp d)) 160 :=
    h.pushFrameEdits.trans (alignment.widen (by omega) (by omega))
  have slot := h.origin.1
  have zero : Read imageBank (finalCursor s d va last page live guardLevel).mem (sp d) 8 0 :=
    ⟨slot.1,same (h.pushEdits.has (h.space slot.2)) 0⟩
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,h.fieldsAfter edits,
    h.requestAfter edits,h.saved alignment,zero,fun ok => edits.has (h.space ok),
    ⟨_,h.pushEdits,alignment⟩,edits⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨k₂,k₈,k₉,k₁₀,k₁₁,k₁₂,k₁₃,k₁₄,k₂₀,k₂₁,k₂₂⟩ := hk
  simp only [finalCursor,cursorResult,maskedAt,shiftedCursor,stagedCursor,scaledAt,checkedCursor,
    openedCursor,pushed,State.set,
    RegMap.get,RegMap.set,ite_eq_right k₂,ite_eq_right k₈,ite_eq_right k₉,ite_eq_right k₁₀,
    ite_eq_right k₁₁,ite_eq_right k₁₂,ite_eq_right k₁₃,ite_eq_right k₁₄,ite_eq_right k₂₀,
    ite_eq_right k₂₁,ite_eq_right k₂₂]

abbrev stagedFor (s : State) (d : Nat) (limit pa : PAddr) (page : Page) (guard : Depth) :=
  stagedCursor s d (direct pa) (direct limit) page (.large guard)

abbrev shiftedFor (s : State) (d : Nat) (limit pa : PAddr) (page : Page) (guard : Depth) :=
  shiftedCursor s d (direct pa) (direct limit) page (.large guard)

abbrev finalFor (s : State) (d : Nat) (limit pa : PAddr) (page live : Page) (guard : Depth) :=
  finalCursor s d (direct pa) (direct limit) page live (.large guard)

theorem enterRunFor (h : ReadyFor s d limit pa page live guard) :
    Early.run entry s prefixSites imageBank = some (shiftPC,stagedFor s d limit pa page guard) :=
  enterCursor h.general

theorem finishRunFor (h : ReadyFor s d limit pa page live guard) :
    Early.run maskPC (shiftedFor s d limit pa page guard) suffixSites imageBank =
      some (targetFor live page,finalFor s d limit pa page live guard) :=
  finishCursor h.general

theorem postFor (h : ReadyFor s d limit pa page live guard) :
    PostFor s (finalFor s d limit pa page live guard) d limit pa page live guard :=
  (postCursor h.general).linear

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
