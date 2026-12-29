import M0.Code.Advance
import M0.Runtime.Geometry.Compact.Proof
import M0.Runtime.Geometry.Search.Link

/-! Compose search, emission and in-place compaction. The boot layout
instantiates this execution theorem with three inputs and six outputs. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Normalize

def init := normalizeRegions_at128 ++ normalizeRegions_at131 ++ normalizeRegions_at132
def liveRegs (k : Nat) (r : RegMap) (h : Addr) :=
  Reserved.update r [(2, sp), (8, Collect.output), (9, destination), (18, h), (19, 0x3000),
    (20, word (k*24)), (21, 0), (22, tmp)]

private def counted (xs dst : Bytes) (n : Nat) : Memory :=
  let a : Span := ⟨phys tmp,0x3008,xs⟩
  [a.set (physical (tmp + 0x3000)) 8 (some (word n)), ⟨phys destination, 0x3000, dst⟩]

private theorem counted_eq (xs dst : Bytes) (n : Nat) :
    counted xs dst n = work (count xs n) dst := by
  have off : (Span.mk (phys tmp) 0x3008 xs).offset (physical (tmp + 0x3000)) = 0x3000 := by
    change (Span.mk (phys tmp) 0x3008 (fun _ => 0)).offset (physical (tmp + 0x3000)) = 0x3000
    decide +kernel
  simp only [counted,Span.set,off]
  rfl

theorem beginScan {k : Nat} (r : RegMap) (xs dst : Bytes) (h : Addr)
    (nonempty : 0 < k) (positive : bcond .BEQ h 0 = false) :
    ∃ s, Early.run afterCopy ⟨liveRegs k r h,work xs dst⟩ init = some (cursor,s) ∧
      stageFor k (work (count xs 0) dst) 0 0 h s := by
  let m := counted xs dst 0
  let n := word (k*24)
  have eq : obligations (fun pc => pc == (rv_next% base [130])) cursor (stageFor k m 0 0 h) afterCopy
      ⟨liveRegs k r h,work xs dst⟩ init =
      (bcond .BEQ h 0 = false ∧ ((sp : Addr) = sp ∧ (0xaaaaaaaaaaaaaaab : Addr) = 0xaaaaaaaaaaaaaaab ∧
       (tmp : Addr) = tmp ∧ (Collect.output : Addr) = Collect.output ∧
       (destination : Addr) = destination ∧ applyWord (· + ·) destination n = destination + n ∧
       (tmp+0x3000 : Addr) = tmp+0x3000 ∧
       applyWord (· + ·) n 0xffffffffffffffe8 = word ((k-1)*24) ∧
       (destination+40 : Addr) = destination+40 ∧ (destination+32 : Addr) = destination+32 ∧
       (511 : Addr) = 511 ∧ (0x3000 : Addr) = 0x3000 ∧ n = n) ∧
       (0 : Addr) = 0 ∧ (0 : Addr) = 0 ∧ h = h ∧ m = m) := by unfold m n; kernel_rfl
  have adjust : n + 0xffffffffffffffe8 = word ((k-1)*24) := by
    unfold n
    rw [show k*24 = (k-1)*24+24 by omega,word,BitVec.ofNat_add (y := 24),BitVec.add_assoc,
      show BitVec.ofNat 64 24 + 0xffffffffffffffe8 = 0 by decide]
    exact BitVec.add_zero _
  unfold m at eq
  rw [counted_eq,applyWord_eq,applyWord_eq,adjust] at eq
  exact Conditions.sound (Eq.mpr eq ⟨positive,restored_ok k,rfl,rfl,rfl,rfl⟩)

theorem Search.Sweep.compacted {k top start : Nat} {steps : List Search.Interval}
    {s : Early.State} {xs dst : Bytes} (path : Search.Sweep k dst top start steps)
    (fits : top < 2^64) (cap : steps.length ≤ 512)
    (hs : stageFor k (work (count xs 0) dst) 0 (word start) (word top) s) :
    ∃ t out, Early.run cursor s (Search.program steps ++ Compact.sites (steps.map Search.Interval.row)) =
        some (Copy.entry,t) ∧ Merge.check t.regs = true ∧ t.mem = work out dst ∧
      encodes out (Compact.compact (steps.map Search.Interval.row)) := by
  have init : encodes (count xs 0) [] := ⟨by kernel_rfl,by simp⟩
  obtain ⟨u,run,st,prev⟩ := path.execute fits (i := 0) (by simpa) hs init.1
  have enc := emitAll_encodes init (steps.map Search.Interval.row) (by simpa)
  simp only [List.length_nil,List.nil_append] at enc
  simp only [Nat.zero_add] at st prev
  obtain ⟨t,out,hr,post⟩ := Compact.fromStage (rs := steps.map Search.Interval.row)
    (by rw [List.length_map]; exact st) (by rw [List.length_map]; exact prev) enc (by simpa)
  exact ⟨t,out,run_chain run hr,post⟩

private theorem splitProgram (l : RegionLayout) :
    Merge.program = init ++ (passes ++ Compact.sites l.regions) := by kernel_rfl

/-- Start with the input array just copied onto the stack. The successful
sweep supplies the strict bounds needed to take the nonempty branch. -/
theorem Search.Sweep.fromCopy {k top : Nat} {steps : List Search.Interval} {dst : Bytes}
    (path : Search.Sweep k dst top 0 steps) (r : RegMap) (xs : Bytes)
    (nonempty : 0 < k) (fits : top < 2^64) (cap : steps.length ≤ 512) :
    ∃ t out, Early.run afterCopy ⟨liveRegs k r (word top),work xs dst⟩
        (init ++ (Search.program steps ++ Compact.sites (steps.map Search.Interval.row))) =
        some (Copy.entry,t) ∧ Merge.check t.regs = true ∧ t.mem = work out dst ∧
      encodes out (Compact.compact (steps.map Search.Interval.row)) := by
  have increases {a : Nat} (p : Search.Sweep k dst top a steps) : a < top := by
    cases p with
    | last _ lt eq => exact eq ▸ lt
    | more _ lt high _ => exact Nat.lt_trans lt high
  have pos := increases path
  have test : bcond .BEQ (word top) 0 = false := by
    rw [bcond,Bool.eq_false_iff,ne_eq,beq_iff_eq]
    intro eq
    have hh := congrArg BitVec.toNat eq
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at hh
    exact (Nat.ne_of_gt pos) hh
  obtain ⟨s0,h0,k0⟩ := beginScan r xs dst _ nonempty test
  obtain ⟨t,out,hr,post⟩ := path.compacted fits cap k0
  exact ⟨t,out,run_chain h0 hr,post⟩

private theorem runFor {l : RegionLayout} (v : l.Valid) (r : RegMap) (xs dst : Bytes) :
    ∃ t out, Early.run afterCopy ⟨liveRegs 3 r (word l.ram.limit),work xs (data l dst)⟩ Merge.program =
      some (Copy.entry,t) ∧ Merge.check t.regs = true ∧
      t.mem = work out (data l dst) ∧ encodes out l.regions := by
  rw [splitProgram l]
  exact (bootSweep v dst).fromCopy r xs (by decide) v.top (by change 6 ≤ 512; decide)

private theorem align (x : Addr) :
    x &&& (0xfffffffffffff000 : Addr) = (x >>> 12) <<< 12 := by
  rw [show (0xfffffffffffff000 : Addr) = BitVec.allOnes 64 <<< 12 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  by_cases h : i < 12
  · simp [h]
  · simp [h,hi, show i - 12 < 64 by omega, show 12 + (i-12) = i by omega]

private theorem pageUp_eq (n : Nat) (h : n + 4095 < 2^64) :
    pageUp (word n) = word (RegionLayout.pageBytes n) := by
  rw [pageUp,align,word,show (0xfff:Addr) = BitVec.ofNat 64 4095 by rfl, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, word, BitVec.toNat_ofNat]
  rfl

private theorem seed {b : BootConfig} (v : (layoutFor b).Valid) (dst : Bytes) :
    seedFor b dst (pageUp kernelBytes) (pageUp b.blobBytes) = data (layoutFor b) dst := by
  have ht := v.top
  have ha := v.after
  have hb := v.gap
  have hc := v.dtbPage
  change b.ram.limit < 2^64 at ht
  change b.dtbStart + RegionLayout.pageBytes b.dtbBytes < b.ram.limit at ha
  change KA.linked.physBase.toNat + RegionLayout.pageBytes kernelBytes.toNat < b.dtbStart at hb
  change b.dtbStart % 4096 = 0 at hc
  have bound : b.dtbBytes + 4095 < 2^64 := by unfold RegionLayout.pageBytes at ha; omega
  have hk : pageUp kernelBytes = word (RegionLayout.pageBytes kernelBytes.toNat) := by decide +kernel
  have hd : pageUp b.blobBytes = word (RegionLayout.pageBytes b.dtbBytes) := pageUp_eq _ bound
  rw [hd,hk]
  simp only [seedFor, data, ramFor, kernel,blobFor, layoutFor,RegionLayout.ofBoot,span,word,
    RamBank.limit, Nat.add_sub_cancel_left, BitVec.ofNat_toNat]
  rfl

theorem mergeOK {b : BootConfig} (v : (layoutFor b).Valid) : Merge.MergeOK b := by
  intro r xs dst
  unfold Merge.startFor
  rw [seed v]
  obtain ⟨t,out,run,ok,hm,enc⟩ := runFor v r xs dst
  change Early.observe afterCopy
    ⟨liveRegs 3 r (word (layoutFor b).ram.limit),work xs (data (layoutFor b) dst)⟩
    Merge.program Copy.entry (Merge.inspectFor b) = some ()
  simp only [Early.observe,run,checkWord_eq,ite_true, Merge.inspectFor,hm]
  have e := (Merge.contents_eq ..).mpr enc
  simp only [work,ok,e,Bool.and_eq_true,checkWord_eq, beq_iff_eq,and_self,ite_true]

end Normalize

end M0.Runtime.Geometry

namespace M0.Regions.Normalize.Merge
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Early

theorem certificate : MergeOK bootConfig :=
  Runtime.Geometry.Normalize.mergeOK linked_valid

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem merge (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs dst : Bytes) (hr : Reserved.known r live = true)
    (hd : records dst (pageUp kernelBytes) (pageUp M0.bootConfig.blobBytes)) (hg : bootGP r) :
    path (GF := GF) cpu c afterCopy (State.own cpu ⟨r, work xs dst⟩)
      rows Copy.entry (result cpu) :=
  certificate.execute cpu hc r xs dst hr hd hg

end M0.Regions.Normalize.Merge
