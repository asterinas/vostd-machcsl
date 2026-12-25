import MachCSL.ArchSem.Wp
import LeanRV64D.PhysMemInterface

/-! Link the generated physical RAM operations to ArchSem requests. -/

namespace MachCSL.ArchSem

variable [platform : Board]
open LeanRV64D.Functions
open Sail.ArchSem (FreeM)
open Iris Iris.BI Iris.ProofMode

def readDone {n : Nat} (r : Except Unit (BitVec (8 * n) × BitVec 0)) :
    LeanRV64D.SailM (BitVec (8 * n) × Unit) :=
  match r with
  | .ok (w, _) => pure (from_bytes_le (Sail.bitvec_to_vecbytes w), ())
  | .error _ => throw Sail.Error.Exit

def writeDone (r : Except Unit Unit) : LeanRV64D.SailM Bool :=
  match r with
  | .ok _ => pure true
  | .error _ => pure false

theorem read_ram_plain (a : LeanRV64D.MemoryAccessType LeanRV64D.mem_payload) (pa : PAddr) (n : Nat) :
    read_ram .Read_plain a (.Physaddr pa) n false =
      (read (.AK_Read (.Read_plain, a)) pa n >>= readDone) := by
  apply congrArg (FreeM.impure (Eff := Event)
    (.inl (.ok (.memRead (request (.AK_Read (.Read_plain, a)) pa n)))))
  funext r
  change Except Unit (BitVec (8 * n) × BitVec 0) at r
  cases r <;> rfl

theorem read_ram_ifetch (pa : PAddr) (n : Nat) :
    read_ram .Read_ifetch (.InstructionFetch ()) (.Physaddr pa) n false =
      (read (.AK_Read (.Read_ifetch, .InstructionFetch ())) pa n >>= readDone) := by
  apply congrArg (FreeM.impure (Eff := Event)
    (.inl (.ok (.memRead (request (.AK_Read (.Read_ifetch, .InstructionFetch ())) pa n)))))
  funext r
  change Except Unit (BitVec (8 * n) × BitVec 0) at r
  cases r <;> rfl

theorem write_ram_plain (a : LeanRV64D.MemoryAccessType LeanRV64D.mem_payload) (pa : PAddr)
    (n : Nat) (v : BitVec (8 * n)) :
    write_ram .Write_plain a (.Physaddr pa) n v () =
      (write (.AK_Write (.Write_plain, a)) pa n (Sail.vecbytes_to_bitvec (to_bytes_le v)) >>=
        writeDone) := by
  apply congrArg (FreeM.impure (Eff := Event)
    (.inl (.ok (.memWrite (request (.AK_Write (.Write_plain, a)) pa n)
      (Sail.vecbytes_to_bitvec (to_bytes_le v)) 0))))
  funext r
  change Except Unit Unit at r
  cases r <;> rfl

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem wp_fetch_ram (cpu : CPU) (pa : PAddr) (n : Nat) (w : BitVec (8 * n))
    (Φ : BitVec (8 * n) × Unit → IProp GF) :
    imgBytes pa n w ∗ ▷ (imgBytes pa n w -∗ Φ (from_bytes_le (Sail.bitvec_to_vecbytes w), ()))
    ⊢ swp cpu (read_ram .Read_ifetch (.InstructionFetch ()) (.Physaddr pa) n false) Φ := by
  rw [read_ram_ifetch]
  iintro ⟨Hb, HΦ⟩
  iapply swp_bind
  iapply swp_sail_mem_read_ifetch cpu _ pa n w rfl
  iframe Hb
  inext
  iintro H
  isimp only [readDone]
  iapply swp_ret
  iapply HΦ $$ H

theorem wp_read_ram (cpu : CPU) (pa : PAddr) (n : Nat)
    (ξ : CtxId) (dq : DFrac) (w : BitVec (8 * n)) (a : LeanRV64D.MemoryAccessType LeanRV64D.mem_payload)
    (hk : akPlain (.AK_Read (.Read_plain, a)) = true)
    (Φ : BitVec (8 * n) × Unit → IProp GF) :
    ctxTok cpu ξ ∗ ctxBytes ξ pa n dq w ∗
    ▷ (ctxTok cpu ξ -∗ ctxBytes ξ pa n dq w -∗ Φ (from_bytes_le (Sail.bitvec_to_vecbytes w), ()))
    ⊢ swp cpu (read_ram .Read_plain a (.Physaddr pa) n false) Φ := by
  rw [read_ram_plain]
  iintro ⟨Ht, Hb, HΦ⟩
  iapply swp_bind
  iapply swp_sail_mem_read_plain cpu _ pa n ξ dq w hk
  iframe Ht Hb
  inext
  iintro Ht Hb
  isimp only [readDone]
  iapply swp_ret
  iapply HΦ $$ Ht Hb

theorem wp_write_ram (cpu : CPU) (pa : PAddr) (n : Nat)
    (ξ : CtxId) (old v : BitVec (8 * n)) (Φ : Bool → IProp GF) :
    ctxTok cpu ξ ∗ ctxBytes ξ pa n (DFrac.own 1) old ∗
    ▷ (ctxTok cpu ξ -∗ ctxBytes ξ pa n (DFrac.own 1) (Sail.vecbytes_to_bitvec (to_bytes_le v)) -∗ Φ true)
    ⊢ swp cpu (write_ram .Write_plain (.Store .Data) (.Physaddr pa) n v ()) Φ := by
  rw [write_ram_plain]
  iintro ⟨Ht, Hb, HΦ⟩
  iapply swp_bind
  iapply swp_sail_mem_write_plain cpu (.AK_Write (.Write_plain, .Store .Data)) pa n ξ old _ rfl rfl
  iframe Ht Hb
  inext
  iintro Ht Hb
  isimp only [writeDone]
  iapply swp_ret
  iapply HΦ $$ Ht Hb

end MachCSL.ArchSem
