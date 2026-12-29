import M0.Runtime.Init.Publish.Release
import M0.Runtime.Init.Publish.Restore
import M0.Runtime.Early.EarlyStart

/-! From the return of parse_memory_regions to the return of the outer
Once initializer. The field stores and memcpy complete before the release
fence and the status update. No assumption is made about the payload
or the previous contents of its destination. -/

namespace M0.Publish
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early
open M0.Rust.PostFdt

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def ready (r : RegMap) : Prop :=
  r.get 2 = stack ∧ r.get 8 = Copy.infoDst ∧ r.get 9 = flag ∧ r.get 18 = (KA.sp - 0x180)

theorem init_eq (r : RegMap) (h : ready r) : init r = r := by
  obtain ⟨hs, hd, hf, hr⟩ := h
  simp only [init, set_known r _ _ hs, set_known r _ _ hd, set_known r _ _ hf, set_known r _ _ hr]

def out (r : RegMap) (xs : Bytes) (w v : Nat → Addr) : RegMap :=
  restored ((finished r xs).set 10 2) w v

theorem result (r : RegMap) (xs : Bytes) (w v : Nat → Addr) :
    (out r xs w v).get 10 = Copy.infoDst ∧ (out r xs w v).get 2 = Rust.stackVA ∧
    (out r xs w v).get 8 = v 0 ∧ (out r xs w v).get 9 = w 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def memory (xs ys : Bytes) : IProp GF :=
  iprop(block (KA.stackTop - 0x3180) Copy.infoSize xs ∗ block (KA.highPA KA.earlyInfo) Copy.infoSize ys)

def state (cpu : CPU) (r : RegMap) (xs ys : Bytes) (w v : Nat → Addr) (st : BitVec 32) :
    IProp GF := iprop(gprFile cpu r ∗ memory xs ys ∗ status earlyPA st ∗ frames w v)

theorem publish (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs ys : Bytes) (w v : Nat → Addr) (hr : ready r)
    (h8 : w 8 = (rv_pc% KA.infoOnce [14])) (h7 : w 7 = Copy.infoDst) (h1 : v 1 = caller) :
    path (GF := GF) cpu c start (state cpu r xs ys w v 1)
      rows caller (state cpu (out r xs w v) (fields r xs) (fields r xs) w v 2) := by
  have hp := (copy_path cpu hc r xs ys).frame iprop(status earlyPA 1 ∗ frames w v)
  rw [init_eq r hr] at hp
  let data := memory (GF := GF) (fields r xs) (fields r xs)
  let r' := (finished r xs).set 10 2
  have he := ((release_path cpu hc r xs).frame iprop(data ∗ frames w v)).consequence
    (A := iprop((gprFile cpu (finished r xs) ∗ data) ∗ status earlyPA 1 ∗ frames w v))
    (B := iprop((gprFile cpu r' ∗ frames w v) ∗ data ∗ status earlyPA 2))
    (by iintro ⟨⟨Hr, Hd⟩, Hs, Hf⟩; iframe Hr Hs Hd Hf)
    (by iintro ⟨⟨Hr, Hs⟩, Hd, Hf⟩; iframe Hr Hf Hd Hs)
  have ht := restore_path cpu hc r' w v rfl h8 h7 h1
  refine ((hp.append he).append (ht.frame _)).consequence ?_ ?_
  · unfold state memory
    iintro ⟨Hr, ⟨Hs, Hd⟩, Hf⟩
    iframe Hr Hs Hd Hf
  · unfold state out
    iintro ⟨⟨Hr, Hf⟩, Hd, Hs⟩
    iframe Hr Hd Hs Hf

end M0.Publish
