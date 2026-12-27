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
def returnPC := KA.frameMeta + 0x16e
def loopPC := KA.frameMeta + 0x18a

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
  ((r.set 11 (trackedStart b)).set 10 1).set 11 (b.limit - trackedStart b)

def counted (r : RegMap) (b : BootConfig) :=
  ((((loaded r b).set 11 (frames b)).set 10 (-1)).set 19 (frames b)).set 9
    (frames b + 63) |>.set 9 (pages b)

def request (r : RegMap) (b : BootConfig) :=
  ((((counted r b).set 11 (amount b)).set 10 4096).set 1
    (KA.frameMeta + 0x166 - 0x2000)).set 1 returnPC

theorem reload (p : Plan b) (sp : r.get 2 = metaSP) (endMem : r.get 18 = b.limit)
    (start : Report.Word m (Report.metaPA + 16) 8 (trackedStart b)) :
    program.step b.ram resumePC ⟨r,m⟩ =
      some (KA.frameMeta + 0x150,⟨loaded r b,m⟩) := by
  have eq : program.step b.ram resumePC ⟨r,m⟩ =
      (Act.run resumePC (resumePC+2) ⟨r,m⟩ (.load .ld 11 2 16) b.ram).bind
        (suffixRun b694 1 b.ram) := by kernel_rfl
  rw [eq, load (op := .ld) (r := r) (d := 11) (rs := 2) (k := 16)
    (va := metaSP + 16) (a := Report.metaPA + 16) (by rw [sp]; rfl) (by rfl)
    (p.legal (metaSP + 16) 8) start (by decide),Option.bind_some]
  have rest : suffixRun b694 1 b.ram (resumePC+2,⟨r.set 11 (trackedStart b),m⟩) =
      some (KA.frameMeta+0x150,⟨((r.set 11 (trackedStart b)).set 10
        (if (trackedStart b).ult (r.get 18) then 1 else 0)).set 11
        (applyWord (· - ·) (r.get 18) (trackedStart b)),m⟩) := by kernel_rfl
  rw [endMem,(span p.valid).1,applyWord_eq] at rest
  exact rest

theorem count (v : b.Valid) :
    program.step b.ram (KA.frameMeta + 0x150) ⟨loaded r b,m⟩ =
      some (KA.frameMeta + 0x160,⟨counted r b,m⟩) := by
  let a := withWord (b.limit - trackedStart b) fun x => x >>> 12
  let c := applyWord (· &&& ·) (-1) a
  let n := applyWord (· + ·) c 63
  have eq : program.step b.ram (KA.frameMeta + 0x150) ⟨loaded r b,m⟩ =
      some (KA.frameMeta + 0x160,⟨(((((loaded r b).set 11 a).set 10 (-1)).set 19 c).set 9 n).set 9
        (withWord n fun x => x >>> 6),m⟩) := by
    unfold n c a loaded
    kernel_rfl
  have all (x : PAddr) : (-1 : PAddr) &&& x = x := BitVec.allOnes_and
  simp only [n,c,a,withWord_eq,applyWord_eq,(span v).2,all,(rounded v).1] at eq
  exact eq

theorem invoke (v : b.Valid) :
    program.step b.ram (KA.frameMeta + 0x160) ⟨counted r b,m⟩ =
      some (KA.earlyAlloc,⟨request r b,m⟩) := by
  unfold request
  rw [← (rounded v).2,← withWord_eq (pages b) (fun x => x <<< 12)]
  kernel_rfl

theorem setup (p : Plan b) (sp : r.get 2 = metaSP) (endMem : r.get 18 = b.limit)
    (start : Report.Word m (Report.metaPA + 16) 8 (trackedStart b)) :
    program.run b.ram resumePC ⟨r,m⟩ 3 = some (KA.earlyAlloc,⟨request r b,m⟩) :=
  first (reload p sp endMem start) (first (count p.valid) (first (k := 0) (invoke p.valid) rfl))

end M0.Runtime.Metadata.Descriptor
