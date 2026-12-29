import M0.Code.MetadataImage
import M0.Layout.DecodedAddress
import M0.Runtime.Format.Rules
import M0.Runtime.Format.Unlock.Spec
import M0.Runtime.PadIntegral.Spec

/-! The reverse scan performs an indirect jump through a read-only
ELF table. Only tags present in the published partition are loaded.
The virtual address, scaled index and target are checked separately
from the code windows at those targets. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL M0.Early Allocation Format
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

def jumpBase : PAddr := rv_addr% KA.metadataSnapshot [(rv_pc% KA.frameMeta [346]), (rv_pc% KA.frameMeta [348])]
def jumpAt (tag : BitVec 8) := jumpBase + (tag.zeroExtend 64 <<< 3)

def target (tag : BitVec 8) : PAddr :=
  match tag.toNat with
  | 1 => (rv_pc% KA.frameMeta [485])
  | 4 => (rv_pc% KA.frameMeta [512])
  | 5 => (rv_pc% KA.frameMeta [521])
  | 8 => (rv_pc% KA.frameMeta [439])
  | _ => 0

def Jump (m : Memory) : Prop :=
  ∀ tag ∈ [1,4,5,8], PadIntegral.Read imageBank m (jumpAt tag) 8 (target tag)

namespace Jump

structure ImageOK (img : Image) : Prop where
  unknown : Literal img (jumpAt 1) 8 (target 1)
  kernel : Literal img (jumpAt 4) 8 (target 4)
  dtb : Literal img (jumpAt 5) 8 (target 5)
  usable : Literal img (jumpAt 8) 8 (target 8)

variable {img : Image} {m t : Memory}

theorem fromImage (code : ImageOK img) (ro : ReadOnly img m) : Jump m := by
  intro tag mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,code.unknown.word ro⟩
  · exact ⟨by decide +kernel,code.kernel.word ro⟩
  · exact ⟨by decide +kernel,code.dtb.word ro⟩
  · exact ⟨by decide +kernel,code.usable.word ro⟩

theorem transport (j : Jump m)
    (save : ∀ {a n v}, Word m a n v → initRoPA.toNat ≤ a.toNat →
      a.toNat+n ≤ initRoPA.toNat + initRoSize → Word t a n v) : Jump t := by
  intro tag mem
  obtain ⟨valid,word⟩ := j tag mem
  refine ⟨valid,save word ?_ ?_⟩
  all_goals
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> decide +kernel

theorem keep {x : PAddr} {k : Nat} (j : Jump m) (write : Writes m t x k)
    (safe : apart x k initRoPA initRoSize := by decide +kernel) : Jump t := by
  apply j.transport
  intro a n v w lo hi
  apply write.keep w
  unfold apart at *
  omega

theorem atResume {b : BootConfig} {ys : Bytes} {q : RegMap} {rest : Memory}
    (code : ImageOK img) (ro : ReadOnly img (Node.Cpus.memory ys m))
    (released : Format.Console.Unlock.Post b ys m q rest) :
    Jump (Node.frame q ys rest).mem :=
  (fromImage code ro).keep released.writes

end Jump
end M0.Runtime.Metadata.Mark
