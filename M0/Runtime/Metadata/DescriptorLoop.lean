import M0.Code.Advance
import M0.Runtime.Metadata.DescriptorInit

/-! Symbolic execution of the linked initialization loop, with a
separate proof for the stores, loop test and arbitrary iteration count. -/

namespace M0.Runtime.Metadata.Descriptor
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Allocation Blocks FrameMeta

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : BootConfig} {a : PAddr} {i j : Nat} {m t u : Memory} {r : RegMap}


structure Live (b : BootConfig) (a : PAddr) (i : Nat) (r : RegMap) : Prop where
  sentinel : r.get 10 = -1
  current : r.get 12 = ptr a i
  stop : r.get 13 = stopPtr a b

private theorem save {off : BitVec 12} {rt : Reg} {pc npc : PAddr}
    (g : Region b a) (hi : i < frameCount b.ram) (ok : a.toNat + 64 * (i+1) ≤ linearLimit)
    (cells : Storage b a m)
    (cur : r.get 12 = ptr a i) (bound : j < 8) (write : j ≠ 6)
    (offset : (56 : PAddr) + off.signExtend 64 = BitVec.ofNat 64 (8 * j))
    (data : r.get rt = value j) :
    Act.run pc npc ⟨r,setWords a i m j⟩ (.store .sd 12 rt off) b.ram =
      some (npc,⟨r,setWords a i m (j+1)⟩) := by
  obtain ⟨phys,ok⟩ := g.legal hi bound ok
  have addr : r.get 12 + off.signExtend 64 = direct (cell a i j) := cur ▸ cellAddr a i j off offset
  have has := (setShape a i m j).has (cells i hi j bound write)
  rw [store (op := .sd) (rs := 12) addr phys ok has,data]
  rw [setWords,stepMem,ite_eq_right write]
  rfl

private theorem test (g : Region b a) (hi : i < frameCount b.ram) (regs : Live b a i r)
    (t : Memory) :
    suffixRun frameMeta_at129 7 b.ram ((rv_next% loopPC [7]),⟨r,t⟩) =
      some ((if i+1 < frameCount b.ram then loopPC else exitPC),
        ⟨r.set 12 (ptr a (i+1)),t⟩) := by
  let changed := r.set 12 (applyWord (· + ·) (r.get 12) 64)
  have eq : suffixRun frameMeta_at129 7 b.ram ((rv_next% loopPC [7]),⟨r,t⟩) =
      (Act.run (rv_next% loopPC [8]) exitPC ⟨changed,t⟩
        (.core (.simple (.branch .BNE 12 13 0x1fe0))) b.ram).bind
        (suffixRun frameMeta_at129 9 b.ram) := by unfold changed; kernel_rfl
  unfold changed at eq
  rw [eq,applyWord_eq,regs.current,succPtr]
  let s := r.set 12 (ptr a (i+1))
  have cond : MachCSL.bcond .BNE (s.get 12) (s.get 13) = decide (i+1 < frameCount b.ram) := by
    change (ptr a (i+1) != r.get 13) = _
    rw [regs.stop]
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne,decide_eq_true_eq,ne_eq,g.stop hi]
    omega
  by_cases more : i+1 < frameCount b.ram
  · rw [ite_eq_left more, branchTaken (pc := (rv_next% loopPC [8])) (dest := loopPC) (k := 0x1fe0)
      (s := 12) (t := 13) (r := s) (cond.trans (decide_eq_true more))]
    rfl
  rw [ite_eq_right more,branch (pc := (rv_next% loopPC [8])) (k := 0x1fe0)
    (s := 12) (t := 13) (r := s) (cond.trans (decide_eq_false more))]
  rfl

theorem step (g : Region b a) (hi : i < frameCount b.ram) (ok : a.toNat + 64 * (i+1) ≤ linearLimit)
    (cells : Storage b a m)
    (regs : Live b a i r) :
    program.step b.ram loopPC ⟨r,m⟩ =
      some ((if i+1 < frameCount b.ram then loopPC else exitPC),
        ⟨r.set 12 (ptr a (i+1)),setWords a i m 8⟩) := by
  have e0 : program.step b.ram loopPC ⟨r,m⟩ =
      (Act.run loopPC (rv_next% loopPC [1]) ⟨r,setWords a i m 0⟩ (.store .sd 12 0 0xfc8) b.ram).bind
        (suffixRun frameMeta_at129 1 b.ram) := by kernel_rfl
  have e1 (t : Memory) : suffixRun frameMeta_at129 1 b.ram ((rv_next% loopPC [1]),⟨r,t⟩) =
      (Act.run (rv_next% loopPC [1]) (rv_next% loopPC [2]) ⟨r,t⟩ (.store .sd 12 0 0xfd0) b.ram).bind
        (suffixRun frameMeta_at129 2 b.ram) := by kernel_rfl
  have e2 (t : Memory) : suffixRun frameMeta_at129 2 b.ram ((rv_next% loopPC [2]),⟨r,t⟩) =
      (Act.run (rv_next% loopPC [2]) (rv_next% loopPC [3]) ⟨r,t⟩ (.store .sd 12 0 0xfd8) b.ram).bind
        (suffixRun frameMeta_at129 3 b.ram) := by kernel_rfl
  have e3 (t : Memory) : suffixRun frameMeta_at129 3 b.ram ((rv_next% loopPC [3]),⟨r,t⟩) =
      (Act.run (rv_next% loopPC [3]) (rv_next% loopPC [4]) ⟨r,t⟩ (.store .sd 12 0 0xfe0) b.ram).bind
        (suffixRun frameMeta_at129 4 b.ram) := by kernel_rfl
  have e4 (t : Memory) : suffixRun frameMeta_at129 4 b.ram ((rv_next% loopPC [4]),⟨r,t⟩) =
      (Act.run (rv_next% loopPC [4]) (rv_next% loopPC [5]) ⟨r,t⟩ (.store .sd 12 0 0xfe8) b.ram).bind
        (suffixRun frameMeta_at129 5 b.ram) := by kernel_rfl
  have e5 (t : Memory) : suffixRun frameMeta_at129 5 b.ram ((rv_next% loopPC [5]),⟨r,t⟩) =
      (Act.run (rv_next% loopPC [5]) (rv_next% loopPC [6]) ⟨r,t⟩ (.store .sd 12 10 0xff0) b.ram).bind
        (suffixRun frameMeta_at129 6 b.ram) := by kernel_rfl
  have e6 (t : Memory) : suffixRun frameMeta_at129 6 b.ram ((rv_next% loopPC [6]),⟨r,t⟩) =
      (Act.run (rv_next% loopPC [6]) (rv_next% loopPC [7]) ⟨r,t⟩ (.store .sd 12 0 0x0) b.ram).bind
        (suffixRun frameMeta_at129 7 b.ram) := by kernel_rfl
  rw [e0,save (j := 0) (rt := 0) (off := 0xfc8) g hi ok cells regs.current
    (by decide) (by decide) (by decide) rfl, Option.bind_some]
  rw [e1,save (j := 1) (rt := 0) (off := 0xfd0) g hi ok cells regs.current
    (by decide) (by decide) (by decide) rfl, Option.bind_some]
  rw [e2,save (j := 2) (rt := 0) (off := 0xfd8) g hi ok cells regs.current
    (by decide) (by decide) (by decide) rfl, Option.bind_some]
  rw [e3,save (j := 3) (rt := 0) (off := 0xfe0) g hi ok cells regs.current
    (by decide) (by decide) (by decide) rfl, Option.bind_some]
  rw [e4,save (j := 4) (rt := 0) (off := 0xfe8) g hi ok cells regs.current
    (by decide) (by decide) (by decide) rfl, Option.bind_some]
  rw [e5,save (j := 5) (rt := 10) (off := 0xff0) g hi ok cells regs.current
    (by decide) (by decide) (by decide) regs.sentinel, Option.bind_some]
  change suffixRun frameMeta_at129 6 b.ram ((rv_next% loopPC [6]),⟨r,setWords a i m 7⟩) = _
  rw [e6,save (j := 7) (rt := 0) (off := 0x0) g hi ok cells regs.current
    (by decide) (by decide) (by decide) rfl, Option.bind_some]
  exact test g hi regs _

theorem run (g : Region b a) (cells : Storage b a m) (regs : Live b a 0 r)
    (bound : i ≤ frameCount b.ram) (mapped : a.toNat + 64 * i ≤ linearLimit) :
    ∃ t : State, program.run b.ram loopPC ⟨r,m⟩ i =
        some ((if i < frameCount b.ram then loopPC else exitPC),t) ∧
      Live b a i t.regs ∧ (∀ k, k ≠ 12 → t.regs.get k = r.get k) ∧ Initialized b a m t.mem i := by
  induction i with
  | zero =>
    have pos := (sizes g.valid).1
    rw [(sizes g.valid).2.1] at pos
    rw [ite_eq_left pos]
    exact ⟨⟨r,m⟩,rfl,regs,fun _ _ => rfl,.refl ..,fun _ h => False.elim (by omega),fun _ _ _ w => w⟩
  | succ i ih =>
    have hi : i < frameCount b.ram := bound
    obtain ⟨⟨s,t⟩,prefixRun,live,keep,init⟩ := ih (Nat.le_of_lt hi) (by omega)
    rw [ite_eq_left hi] at prefixRun
    have now : Storage b a t := fun k h l hl d => init.has (cells k h l hl d)
    have body := step g hi mapped now live
    refine ⟨_,Allocation.transfer prefixRun (first (k := 0) body rfl),
      ⟨live.sentinel,rfl,live.stop⟩,?_,init.succ g hi cells⟩
    intro k hk
    change (s.set 12 (ptr a (i+1))).get k = _
    rw [← keep k hk]
    simp only [RegMap.get,RegMap.set,ite_eq_right hk]

end M0.Runtime.Metadata.Descriptor
