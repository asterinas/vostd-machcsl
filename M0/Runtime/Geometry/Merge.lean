import M0.Runtime.Geometry.Emit

/-! Establish the merger's execution certificate from ordered,
page-aligned source intervals. The final compaction loop self-copies
each record because no two adjacent output tags agree. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

namespace Normalize

private def init := b0 ++ b1 ++ b2
private def liveRegs (r : RegMap) (h : Addr) :=
  Reserved.update r [(2, sp), (8, Collect.output), (9, destination), (18, h), (19, 0x3000),
    (20, 0x48), (21, 0), (22, tmp)]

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

private theorem beginScan (r : RegMap) (xs dst : Bytes) (h : Addr) :
    let m := counted xs dst 0
    obligations (fun pc => pc == base + 0x172) cursor (stage m 0 0 h) afterCopy
      ⟨liveRegs r h,work xs dst⟩ init =
      (bcond .BEQ h 0 = false ∧ (0 : Addr) = 0 ∧ (0 : Addr) = 0 ∧ h = h ∧ m = m) := by
  dsimp only
  kernel_rfl

private def finishOps : List (List Site × Nat) :=
  (replay Merge.all [27,28,29,30,31,32,33],24) :: groups.drop 1

private def step (p : Pass) := p.program ++ push

private theorem splitProgram :
    Merge.program = init ++ (step .low ++ (step .first ++ (step .image ++
      (step .middle ++ (step .blob ++ (step .last ++ flatten finishOps)))))) := by kernel_rfl

private def table (l : RegionLayout) (xs : Bytes) :=
  emitAll 0 (count xs 0) l.regions

private def completed (m : Memory) (p : Option (Addr × Early.State)) : Prop :=
  match p with
  | some (pc,t) => if checkWord pc Copy.entry && Merge.check t.regs then t.mem = m else False
  | _ => False

private theorem endScan (r : RegMap) (xs dst : Bytes) (l : RegionLayout) :
    let q := (regs r 6 (word l.ram.limit) (word l.ram.limit)).set 28 5
    let m := counted (table l xs) dst 6
    completed m (Merge.execute exit ⟨q,work (table l xs) dst⟩ finishOps) = (m = m) := by
  dsimp only
  kernel_rfl

private theorem encoded (l : RegionLayout) (xs : Bytes) : encodes (count (table l xs) 6) l.regions := by
  have init : encodes (count xs 0) [] := ⟨by kernel_rfl,by simp⟩
  have out : encodes (table l xs) l.regions := emitAll_encodes init l.regions (by change 0 + 6 ≤ 512; decide)
  have h : read (table l xs) 0x3000 8 = word 6 := out.1
  rw [count,Dram.unchanged _ h]
  exact out

private theorem finish {l : RegionLayout} (xs dst : Bytes) {s : Early.State}
    (hs : stage (work (table l xs) dst) 6 (word l.ram.limit) (word l.ram.limit) s)
    (h5 : s.regs.get 28 = 5) :
    ∃ t, Early.run exit s (flatten finishOps) = some (Copy.entry,t) ∧
      Merge.check t.regs = true ∧ t.mem = work (count (table l xs) 6) dst := by
  obtain ⟨r,m⟩ := s
  unfold stage at hs
  split at hs
  case isFalse => contradiction
  rename_i ok
  obtain ⟨hn,hx,hh,hm⟩ := hs
  dsimp only at hn hx hh hm ok h5
  have eq := endScan r xs dst l
  dsimp only at eq
  rw [regs_eq ok hn hx hh, set_known r _ _ h5, counted_eq] at eq
  have output := Eq.mpr eq rfl
  rw [hm, ← Merge.execute_eq]
  unfold completed at output
  split at output
  case h_2 => contradiction
  rename_i pc t run
  split at output
  case isFalse => contradiction
  rename_i hp
  simp only [Bool.and_eq_true,checkWord_eq] at hp
  exact ⟨t,run.trans (by rw [hp.1]),hp.2,output⟩

private theorem positive {l : RegionLayout} (v : l.Valid) :
    bcond .BEQ (word l.ram.limit) 0 = false := by
  have h := v.after
  have g := v.top
  rw [bcond]
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,beq_iff_eq]
  intro eq
  have hh := congrArg BitVec.toNat eq
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt g] at hh
  change l.ram.limit = 0 at hh
  omega

private theorem runFor {l : RegionLayout} (v : l.Valid) (r : RegMap) (xs dst : Bytes) :
    ∃ t, Early.run afterCopy ⟨liveRegs r (word l.ram.limit),work xs (data l dst)⟩ Merge.program =
      some (Copy.entry,t) ∧ Merge.check t.regs = true ∧
      t.mem = work (count (table l xs) 6) (data l dst) := by
  have eq := beginScan r xs (data l dst) (word l.ram.limit)
  rw [counted_eq] at eq
  obtain ⟨s0,h0,k0⟩ := Conditions.sound (Eq.mpr eq ⟨positive v,rfl,rfl,rfl,rfl⟩)
  obtain ⟨s1,h1,k1,_⟩ := iteration .low v _ dst k0 (by kernel_rfl)
  obtain ⟨s2,h2,k2,_⟩ := iteration .first v _ dst k1 (updated .low _ _)
  obtain ⟨s3,h3,k3,_⟩ := iteration .image v _ dst k2 (updated .first _ _)
  obtain ⟨s4,h4,k4,_⟩ := iteration .middle v _ dst k3 (updated .image _ _)
  obtain ⟨s5,h5,k5,_⟩ := iteration .blob v _ dst k4 (updated .middle _ _)
  obtain ⟨s6,h6,k6,last⟩ := iteration .last v _ dst k5 (updated .blob _ _)
  rw [splitProgram]
  exact chain h0 (chain h1 (chain h2 (chain h3 (chain h4 (chain h5
    (chain h6 (finish (l := l) xs (data l dst) k6 last)))))))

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
  obtain ⟨t,run,ok,hm⟩ := runFor v r xs dst
  change Early.observe afterCopy
    ⟨liveRegs r (word (layoutFor b).ram.limit),work xs (data (layoutFor b) dst)⟩
    Merge.program Copy.entry (Merge.inspectFor b) = some ()
  simp only [Early.observe,run,checkWord_eq,ite_true, Merge.inspectFor,hm]
  have e := (Merge.contents_eq ..).mpr (encoded (layoutFor b) xs)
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
