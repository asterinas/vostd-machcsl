import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Allocation.Issue
import M0.Runtime.Geometry.Bounds

/-! The return from write_log_record to the actual descriptor allocation.
The tracked start is reloaded from the stack. The limit survives in s2.
The compiler rounds 64 descriptors into one 4 KiB metadata page. -/

namespace M0.Runtime.Metadata.Descriptor
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Allocation Blocks FrameMeta

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : BootConfig} {m : Memory} {r : RegMap}

def frames (b : BootConfig) := BitVec.ofNat 64 (frameCount b.ram)
def pages (b : BootConfig) := BitVec.ofNat 64 (pageCount b.ram)
def amount (b : BootConfig) := BitVec.ofNat 64 (bytesFor b.ram)
def returnPC := rv_pc% KA.frameMeta [120]
def loopPC := rv_pc% KA.frameMeta [129]

theorem sizes (v : b.Valid) :
    0 < (frames b).toNat ∧ (frames b).toNat = frameCount b.ram ∧
    (pages b).toNat = pageCount b.ram ∧ (amount b).toNat = bytesFor b.ram ∧
    bytesFor b.ram < 2^63 := by
  have h := (countBounds v).1
  have k := (countBounds v).2.2.2
  have bound := v.top
  unfold frameCount at k
  unfold pageCount frameCount at h
  simp only [frames,pages,amount,bytesFor,pageCount,frameCount,BitVec.toNat_ofNat]
  omega

theorem span (v : b.Valid) :
    (trackedStart b).ult b.limit = true ∧
    (b.limit - trackedStart b) >>> 12 = frames b := by
  have l := spanFrames v
  have pos := (sizes v).1
  have eq := (sizes v).2.1
  have lt : (trackedStart b).toNat < b.limit.toNat := by omega
  refine ⟨decide_eq_true lt,BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub_of_le (Nat.le_of_lt lt),eq]
  exact l

theorem rounded (v : b.Valid) :
    (frames b + 63) >>> 6 = pages b ∧ pages b <<< 12 = amount b := by
  obtain ⟨_,f,p,n,_⟩ := sizes v
  have k := (countBounds v).2.2.2
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_add,f,p,pageCount]
    change ((frameCount b.ram + 63) % 2^64) / 64 = _
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,p,n,bytesFor]
  exact Nat.mod_eq_of_lt (by have := (sizes v).2.2.2.2; unfold bytesFor at this; omega)

def loaded (r : RegMap) (b : BootConfig) :=
  ((r.set 11 (trackedStart b)).set 10 (b.limit - trackedStart b)).set 11 0

def counted (r : RegMap) (b : BootConfig) :=
  ((((loaded r b).set 11 (-1)).set 10 (b.limit - trackedStart b)).set 19 (frames b)).set 9
    (frames b + 63) |>.set 9 (pages b)

def request (r : RegMap) (b : BootConfig) :=
  ((((counted r b).set 11 (amount b)).set 10 4096).set 1
    (PcRel.upper (rv_pc% KA.frameMeta [118]) KA.earlyAlloc)).set 1 returnPC

theorem reload (p : Plan b) (sp : r.get 2 = metaSP) (endMem : r.get 18 = b.limit)
    (start : Report.Word m (Report.metaPA + 16) 8 (trackedStart b)) :
    program.step b.ram resumePC ⟨r,m⟩ =
      some ((rv_pc% KA.frameMeta [111]),⟨loaded r b,m⟩) := by
  have eq : program.step b.ram resumePC ⟨r,m⟩ =
      (Act.run resumePC (rv_next% resumePC [1]) ⟨r,m⟩ (.load .ld 11 2 16) b.ram).bind
        (suffixRun frameMeta_at108 1 b.ram) := by kernel_rfl
  rw [eq, load (op := .ld) (r := r) (d := 11) (rs := 2) (k := 16)
    (va := metaSP + 16) (a := Report.metaPA + 16) (by rw [sp]; rfl) (by rfl)
    (p.legal (metaSP + 16) 8) start (by decide),Option.bind_some]
  have rest : suffixRun frameMeta_at108 1 b.ram ((rv_next% resumePC [1]),⟨r.set 11 (trackedStart b),m⟩) =
      some ((rv_pc% KA.frameMeta [111]),⟨((r.set 11 (trackedStart b)).set 10
        (applyWord (· - ·) (r.get 18) (trackedStart b))).set 11
        (if (r.get 18).ult (applyWord (· - ·) (r.get 18) (trackedStart b)) then 1 else 0),m⟩) := by
    kernel_rfl
  have noBorrow : b.limit.ult (b.limit - trackedStart b) = false := by
    have lt : (trackedStart b).toNat < b.limit.toNat := of_decide_eq_true (span p.valid).1
    change decide (b.limit.toNat < (b.limit - trackedStart b).toNat) = false
    rw [BitVec.toNat_sub_of_le (Nat.le_of_lt lt)]
    exact decide_eq_false (by omega)
  rw [endMem,applyWord_eq,noBorrow] at rest
  exact rest

theorem count (v : b.Valid) :
    program.step b.ram (rv_pc% KA.frameMeta [111]) ⟨loaded r b,m⟩ =
      some ((rv_pc% KA.frameMeta [116]),⟨counted r b,m⟩) := by
  let a := applyWord (· &&& ·) (b.limit - trackedStart b) (-1)
  let c := withWord a fun x => x >>> 12
  let n := applyWord (· + ·) c 63
  have eq : program.step b.ram (rv_pc% KA.frameMeta [111]) ⟨loaded r b,m⟩ =
      some ((rv_pc% KA.frameMeta [116]),⟨(((((loaded r b).set 11 (-1)).set 10 a).set 19 c).set 9 n).set 9
        (withWord n fun x => x >>> 6),m⟩) := by
    unfold n c a loaded
    kernel_rfl
  have all (x : PAddr) : x &&& (-1 : PAddr) = x := BitVec.and_allOnes
  simp only [n,c,a,withWord_eq,applyWord_eq,(span v).2,all,(rounded v).1] at eq
  exact eq

theorem invoke (v : b.Valid) :
    program.step b.ram (rv_pc% KA.frameMeta [116]) ⟨counted r b,m⟩ =
      some (KA.earlyAlloc,⟨request r b,m⟩) := by
  unfold request
  rw [← (rounded v).2,← withWord_eq (pages b) (fun x => x <<< 12)]
  kernel_rfl

theorem setup (p : Plan b) (sp : r.get 2 = metaSP) (endMem : r.get 18 = b.limit)
    (start : Report.Word m (Report.metaPA + 16) 8 (trackedStart b)) :
    program.run b.ram resumePC ⟨r,m⟩ 3 = some (KA.earlyAlloc,⟨request r b,m⟩) :=
  first (reload p sp endMem start) (first (count p.valid) (first (k := 0) (invoke p.valid) rfl))

end M0.Runtime.Metadata.Descriptor
