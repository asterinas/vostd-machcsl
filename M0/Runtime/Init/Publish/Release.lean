import M0.Runtime.Init.Publish.Fields

/-! Release the second Once after filling its data area. The single
byte store changes only the low byte of the synchronization word. -/

namespace M0.Publish
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early
open M0.Rust.PostFdt

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def bytes (w : BitVec 32) : Bytes := nthByte (n := 4) w

theorem release_check (r : RegMap) (xs : Bytes) :
    Early.run Copy.infoRet ⟨finished r xs, single earlyPA 4 (bytes 1)⟩ release =
      some (popPC, ⟨(finished r xs).set 10 2,
        single earlyPA 4 (write (bytes 1) 0 1 2)⟩) := by
  let u := (finished r xs).set 10 2
  have head : Early.run Copy.infoRet ⟨finished r xs, single earlyPA 4 (bytes 1)⟩ (release.take 2) =
      some ((rv_pc% KA.infoSlow [123]), ⟨u, single earlyPA 4 (bytes 1)⟩) := by unfold u; kernel_rfl
  rw [← List.take_append_drop 2 release, run_append, head, Option.bind_some]
  have e : effective u 9 0 = (KA.earlyInfo + 0x3070) := by rfl
  exact store_one (rv_pc% KA.infoSlow [123]) popPC u earlyPA 4 (bytes 1) (release.drop 2)
    0 .sb 2 (release[2]'(by decide +kernel)) 9 10 0
    (by rfl) (by rfl) (by rfl) (by rfl) (by rw [e]; decide +kernel)
    (by rw [e]; decide +kernel) (by rw [e]; decide +kernel) (by rfl)

theorem updated (i : Nat) (hi : i < 4) :
    write (bytes 1) 0 1 2 i = bytes 2 i := by
  match i with
  | 0 | 1 | 2 | 3 => decide +kernel
  | _ + 4 => omega

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

theorem release_path (r : RegMap) (xs : Bytes) :
    path (GF := GF) cpu c Copy.infoRet
      iprop(gprFile cpu (finished r xs) ∗ status earlyPA 1)
      (code release) popPC
      iprop(gprFile cpu ((finished r xs).set 10 2) ∗ status earlyPA 2) := by
  have h := Early.run_path cpu c hc _ _ _ _ _ (release_check r xs)
  refine h.consequence (oneBlock ..).2 ?_
  exact (oneBlock ..).1.trans (sep_mono .rfl (block_congr updated))

end M0.Publish
