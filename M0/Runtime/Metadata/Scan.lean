import M0.Runtime.Metadata.Cells
import Batteries.Tactic.OpenPrivate

/-! The register and stack results of the six-entry metadata scan on
the live memory partition. The symbolic comparisons are shared with
the region proof in Geometry.Scan. -/
namespace M0.Runtime.Metadata
open M0.Mapped M0.Bare MachCSL LeanRV64D M0.Early M0.Regions.Normalize M0.Rust.PostFdt Report Geometry
open private M0.Runtime.Geometry.Scan.choices M0.Runtime.Geometry.Scan.justified
  M0.Runtime.Geometry.Scan.pick from M0.Runtime.Geometry.Scan

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

def Stored (m : Memory) : Prop :=
  Word m (metaPA - 8) 8 FrameMeta.resumePC ∧
  Word m (metaPA + 0x158) 8 (KA.ostdInit + 0xf6) ∧
  Word m (Report.log + 0xf) 1 6 ∧
  Word m (Report.log + 0x10) 8 1 ∧
  Word m (Report.log + 0x18) 8 0 ∧
  Word m (Report.log + 0x20) 8 (FrameMeta.metaSP + 0x68) ∧
  Word m (Report.log + 0x28) 8 (FrameMeta.logSP + 0xf) ∧
  Word m (Report.log + 0x30) 8 (KA.writeLog + 0x46 - 0x1000 - 0x338) ∧
  Word m (Report.log + 0x38) 8 (FrameMeta.logSP + 0x10) ∧
  Word m (Report.log + 0x40) 8 (KA.writeLog + 0x54 + 0x7000 + 0x226) ∧
  Word m (Report.log + 0x48) 8 (FrameMeta.logSP + 0x20) ∧
  Word m (Report.log + 0x50) 8 (KA.writeLog + 0x64 + 0x7000 + 0x20c) ∧
  Word m (metaPA + 0x38) 8 FrameMeta.metaSP ∧
  Word m (metaPA + 0x40) 8 (KA.frameMeta + 0xf4 - 0x5000 + 0x606)

instance (m : Memory) : Decidable (Stored m) := by unfold Stored; infer_instance

def Ready (r : RegMap) :=
  r.get 8 = KA.serialPort ∧ r.get 2 = FrameMeta.logSP ∧ bootGP r

instance (r : RegMap) : Decidable (Ready r) := by unfold Ready bootGP; infer_instance

private def compact (l : RegionLayout) (vs : Bytes) := fixed (Allocator.seedFor l.regions vs)

private def post (l : RegionLayout) (vs : Bytes) (s : State) : Prop :=
  match s.mem with
  | x :: y :: rest =>
    if checkWord x.base lower && x.len == 0x1a8 && checkWord y.base savePA && y.len == 0x28 &&
      checkWord (s.regs.get 8) KA.serialPort && checkWord (s.regs.get 2) FrameMeta.logSP &&
      checkWord (s.regs.get 3) KA.cpuLocal && decide (Stored (x :: y :: rest)) then
      s.regs.get 18 = BitVec.ofNat 64 l.ram.limit ∧
      read x.bytes 0x70 8 = BitVec.ofNat 64 (FrameMeta.trackedBase l.ram) ∧
      read x.bytes 0x78 8 = BitVec.ofNat 64 l.ram.limit ∧
      read x.bytes 0x80 8 = BitVec.ofNat 64 (FrameMeta.trackedBase l.ram) ∧
      rest = compact l vs
    else False
  | _ => False

private theorem symbolic (l : RegionLayout) (r : RegMap) (xs ys vs : Bytes) :
    Conditions.obligations M0.Runtime.Geometry.Scan.pick FrameMeta.csrPC (post l vs) KA.frameMeta
      ⟨((r.set 3 KA.cpuLocal).set 1 (KA.ostdInit + 0xf6)).set 2 KernelInit.linked.second,
        work xs ys (Allocator.seedFor l.regions vs)⟩ FrameMeta.program = M0.Runtime.Geometry.Scan.choices l (compact l vs) := by
  kernel_rfl

variable {b : BootConfig} {s : State} {vs : Bytes}

private theorem stackWord (a : PAddr) (off : Nat) {xs : Bytes} {m : Memory} {x : BitVec (8*8)}
    (h : read xs off 8 = x)
    (ho : a.toNat - lower.toNat = off)
    (hit : (Span.mk lower 0x1a8 (fun _ => 0)).covers a 8 = true) :
    Word (⟨lower,0x1a8,xs⟩ :: m) a 8 x := by
  rw [Allocation.head_word (s := ⟨lower,0x1a8,xs⟩) hit]
  simpa only [Span.read,Span.offset,ho] using h

private theorem result (h : post (layoutFor b) vs s)
    (hv : encodes (Early.slice vs 0x38) (layoutFor b).regions) :
    Ready s.regs ∧ s.regs.get 18 = b.limit ∧ Report.Stack b s.mem ∧
      ∃ x y, s.mem = work x y vs := by
  unfold post at h
  split at h
  case h_2 => contradiction
  rename_i x y rest eq
  split at h
  case isFalse => contradiction
  rename_i ok
  obtain ⟨hi,lo,limit,copy,tail⟩ := h
  rw [compact, Allocator.seedFor_eq _ _ hv] at tail
  subst rest
  obtain ⟨a,n,xs⟩ := x
  obtain ⟨d,k,ys⟩ := y
  simp only [Bool.and_eq_true, checkWord_eq, beq_iff_eq, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨rfl,rfl,rfl,rfl,ha,hs,hg,stored⟩ := ok
  rw [eq]
  refine ⟨⟨ha,hs,hg⟩,hi,⟨?_,?_,?_,stored⟩,xs,ys,rfl⟩
  · exact stackWord metaPA 0x70 lo (by decide +kernel) (by decide +kernel)
  · exact stackWord (metaPA + 8) 0x78 limit (by decide +kernel) (by decide +kernel)
  · exact stackWord (metaPA + 16) 0x80 copy (by decide +kernel) (by decide +kernel)

theorem scan (valid : (layoutFor b).Valid) (r : RegMap) (xs ys : Bytes)
    (link : r.get 1 = KA.ostdInit + 0xf6) (sp : r.get 2 = KernelInit.linked.second)
    (gp : bootGP r) (hv : encodes (Early.slice vs 0x38) (layoutFor b).regions) :
    ∃ t, program.run b.ram KA.frameMeta ⟨r,work xs ys vs⟩ 53 = some (FrameMeta.csrPC,t) ∧
      Ready t.regs ∧ t.regs.get 18 = b.limit ∧ Report.Stack b t.mem ∧
      ∃ x y, t.mem = work x y vs := by
  obtain ⟨t,run,h⟩ := Conditions.sound
    (Eq.mpr (symbolic (layoutFor b) r xs ys vs) (M0.Runtime.Geometry.Scan.justified valid _))
  rw [set_known r _ _ gp, set_known r _ _ link, set_known r _ _ sp, Allocator.seedFor_eq _ _ hv] at run
  exact ⟨t,scanRoute (backing valid _ _ _) run,result h hv⟩

end M0.Runtime.Metadata
