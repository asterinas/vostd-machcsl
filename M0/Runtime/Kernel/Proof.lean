import M0.Runtime.Format.Range
import M0.Runtime.Format.Descriptors
import M0.Runtime.Format.KernelFields.Terminal
import M0.Safety.Spill

/-! The descriptor route reuses a single sequence of continuation steps.
If AP copies cross the low pool boundary, only the first formatter call
is justified. Both paths use the same firmware interface. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped Format

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] {img : Image}

abbrev Route (GF : BundledGFunctors) :=
  Checkpoint GF → (RegFile → MConf) → KernelResume GF → Prop

def descriptorsAt (img : Image) (route : Route GF) : Prop :=
  i.reachesInfo k img (fun pt => route pt afterService resumeAt)
    (fun n => route (i.descriptorPoint k img n) logConfig
      (Binary.resumeAt (metadataToken i.config (i.hart k))))

def boundary (img : Image) (route : Route GF) : Prop :=
  if room i.config then i.descriptorsAt k img route
  else i.spillAt k img (fun pt => route pt afterService resumeAt)

theorem descriptorsAt.map {src dst : Route GF} (done : i.descriptorsAt k img src)
    (step : ∀ pt post resume, src pt post resume → dst pt post resume) :
    i.descriptorsAt k img dst := by
  obtain ⟨ap,⟨fmt,report⟩,hit,last⟩ := done
  exact ⟨ap,⟨step _ _ _ fmt,report⟩,hit,step _ _ _ last⟩

theorem boundary.map {src dst : Route GF} (done : i.boundary k img src)
    (step : ∀ pt post resume, src pt post resume → dst pt post resume) :
    i.boundary k img dst := by
  unfold boundary at done ⊢
  split <;> rename_i h
  · rw [ite_eq_left h] at done
    exact descriptorsAt.map i k done step
  · rw [ite_eq_right h] at done
    exact spillAt.map i k done (fun pt => step pt _ _)

variable [BootWindow]

theorem flowDescriptors (c : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (alloc : Kspace.ImageOK img)
    (dots : Console.Dots img) (data : Console.EndBytes img) (clear : tablesClear img = true)
    (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config) :
    i.descriptorsAt (GF := GF) k img (fun pt post resume => i.Flow k img pt post resume) := by
  have staticFields := i.fieldsAtAP c geo (i.geometryFits geo code.linked.tailLayout fits)
  obtain ⟨ap,fmt,hit,info⟩ := i.flowInfo (GF := GF) k c code fits geo
  let n := ap + Metadata.suffixBlocks i.config
  have nested : i.Flow k img (i.nestedPoint (GF := GF) k img n) logConfig :=
    Flow.next i k info fun s fw => i.toNested k s code n (i.initial img fw)
  have message : i.Flow k img (i.messagePoint (GF := GF) k img n) logConfig :=
    Flow.next i k nested fun s fw => i.toMessage k (n := n) s code (i.initial img fw)
  have range : i.Flow k img (i.rangePoint (GF := GF) k img n) logConfig :=
    Flow.next i k message fun s fw => i.toRange k (n := n) s code dots (i.initial img fw)
  have logged : i.Flow k img (i.loggedPoint (GF := GF) k img n) logConfig :=
    Flow.next i k range fun s fw => i.toLogged k (n := n) s code data (i.initial img fw)
  refine ⟨ap,fmt,hit,Flow.next i k logged ?_⟩
  intro s fw
  have fields : i.logFields k img n s.regs := by
    intro r xs m initial
    have start := initial.reached
    rw [entryRegisters.start i k s.entry s.registers img] at start
    intro a len value field
    exact i.fieldsAtLog k staticFields geo start field
  exact i.toDescriptors k (n := n) s fields code alloc fits geo clear (i.loaded img fw fits)

def SupportedLayout (b : BootConfig) : Prop := Geometry.Suitable b ∨ Geometry.Crossing b

omit [BootWindow] [CurCtx] in
theorem headerMapped (h : SupportedLayout i.config) : pa.toNat + 40 ≤ 2^39 := by
  refine Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) ?_
  rcases h with geo | cross
  · exact i.mappedOfSuitable geo
  exact i.mappedOfSuitable cross.1

theorem flowBoundary (c : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (alloc : Kspace.ImageOK img)
    (dots : Console.Dots img) (data : Console.EndBytes img) (clear : tablesClear img = true)
    (fits : img.fits i.config = true) (layout : SupportedLayout i.config) :
    i.boundary (GF := GF) k img (fun pt post resume => i.Flow k img pt post resume) := by
  unfold boundary
  rcases layout with geo | cross
  · rw [ite_eq_left (geo.room i.supported.valid)]
    exact i.flowDescriptors k c code alloc dots data clear fits geo
  rw [ite_eq_right cross.notRoom]
  apply i.spill_of_run k c code.linked fits cross
  intro n
  exact i.flowRun k code.linked.toProgramCode fits (i.geometryFits cross.1 code.linked.tailLayout fits)

abbrev execution (img : Image) (GF : BundledGFunctors) [MachGS hlc GF] [CurCtx] : Route GF :=
  fun pt post resume => i.Flow k img pt post resume

abbrev supervisorEntry (img : Image) (GF : BundledGFunctors) [MachGS hlc GF] [CurCtx] : Route GF :=
  fun pt post resume => i.kernelTo k img pt post resume

theorem kernelBoundary (code : FindCode img) (fits : img.fits i.config = true)
    (layout : SupportedLayout i.config) (run : i.boundary k img (i.execution k img GF)) :
    i.boundary k img (i.supervisorEntry k img GF) :=
  boundary.map i k run fun _ _ _ => i.fromEntry k code fits (i.headerMapped layout)

end M0.Runtime.Input
