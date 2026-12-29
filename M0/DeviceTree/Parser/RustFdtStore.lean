import M0.DeviceTree.Parser.RustFdtBody

/-! Reconstruct the ten 32-bit header words and the two 64-bit slice
fields in the stack return area, in the store order of the ELF. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- The first eight stores write indices 2 through 9, the last two
write the magic and the total size at indices 0 and 1. -/
def fill (h : Header) (w : Words) (n : Nat) : Words :=
  fun j => if (j + 8) % 10 < n then word h j else w j

theorem fill_zero (h : Header) (w : Words) : fill h w 0 = w := by
  funext i
  simp [fill]

theorem fill_done (h : Header) (w : Words) : fill h w 10 = word h := by
  funext i
  simp [fill, Nat.mod_lt _ (by decide : 0 < 10)]

def magicReg (r : RegMap) : RegMap := r.set 13 0xffffffffd00dfeed

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [BootWindow] in
private theorem field_access (h : Header) (w : Words) (ptr len : Addr) (F G : IProp GF)
    (i n : Nat) (hi : i < 10) (hn : (i + 8) % 10 = n) :
    F ∗ G ∗ result ptr len (fill h w n) ⊢ bytesPointsTo (fieldPA i) 4 (DFrac.own 1) (w i) ∗
      (bytesPointsTo (fieldPA i) 4 (DFrac.own 1) (word h i) -∗ F ∗ G ∗ result ptr len (fill h w (n + 1))) := by
  have hm := fields_access (GF := GF) (fill h w n) (fill h w (n + 1)) i hi (by
    intro j hj he
    unfold fill
    split <;> split <;> first | rfl | omega)
  rw [show fill h w n i = w i by simp [fill, hn],
    show fill h w (n + 1) i = word h i by simp [fill, hn]] at hm
  unfold result
  iintro ⟨HF, HG, Hptr, Hlen, Hwords⟩
  icases hm $$ Hwords with ⟨Hw, Hclose⟩
  iframe Hw
  iintro Hw
  iframe HF HG Hptr Hlen
  iapply Hclose $$ Hw

private theorem field_exec (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc npc : Addr) (r : RegMap) (ha : r.get 10 = resultVA)
    (h : Header) (w : Words) (ptr len : Addr) (F G : IProp GF)
    (imm : BitVec 12) (rs : Reg) (i n : Nat) (hv : BitVec.setWidth 32 (r.get rs) = word h i)
    (hi : i < 10 := by decide) (hn : (i + 8) % 10 = n := by decide)
    (hal : (resultVA + BitVec.signExtend 64 imm).toNat % 4 = 0 := by decide +kernel)
    (hr : inRam (fieldPA i) 4 := by exact BootWindow.ram (by decide +kernel))
    (hp : (fieldPA i).toNat % 4 = 0 := by decide +kernel)
    (ht : 0xffffffff80200000 ≤ (resultVA + BitVec.signExtend 64 imm).toNat ∧
      (resultVA + BitVec.signExtend 64 imm).toNat < 0xffffffff80400000 ∧
      phys (resultVA + BitVec.signExtend 64 imm) = fieldPA i := by decide +kernel) :
    execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      (.STORE (imm, .Regidx rs, .Regidx 10, 4)) pc npc npc
      iprop(T cpu ∗ gprFile cpu r ∗ F ∗ G ∗ result ptr len (fill h w n))
      iprop(T cpu ∗ gprFile cpu r ∗ F ∗ G ∗ result ptr len (fill h w (n + 1))) := by
  have st := execSpecF_swMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    pc npc imm 10 rs r (fieldPA i) (w i) (by rw [ha]; exact hal) hr hp
    (by rw [ha]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))) ht)
  rw [← BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64), hv] at st
  exact st.memAccess (field_access h w ptr len F G i n hi hn)

theorem storePath {blob : Addr} (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (h : Header) (ha : Accepts h) (ho : Output blob r h)
    (ptr len : Addr) (w : Words) (F G : IProp GF) :
    path cpu c (rv_pc% KA.fromPtr [134]) iprop(gprFile cpu r ∗ F ∗ G ∗ result ptr len w)
      storeRows (rv_pc% KA.fromPtr [148]) iprop(gprFile cpu (magicReg r) ∗ F ∗ G ∗
        result (linearVA blob) (BitVec.setWidth 64 (word h 1)) (word h)) := by
  let r1 := r.set 13 0xffffffffd00e0000
  let r2 := r1.set 13 0xffffffffd00dfeed
  have a0 : r2.get 10 + BitVec.signExtend 64 0#12 = resultVA := by
    rw [show r2.get 10 = resultVA from ho.out]; decide +kernel
  have a1 : r2.get 10 + BitVec.signExtend 64 8#12 = (KA.sp - 0x38) := by
    rw [show r2.get 10 = resultVA from ho.out]; decide +kernel
  have s0 := execSpecF_sdMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.fromPtr [144]) (rv_pc% KA.fromPtr [145]) 0#12 10 11 r2 (KA.stackTop - 0x40) ptr
    (by rw [a0]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [a0]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  have s1 := execSpecF_sdMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (rv_pc% KA.fromPtr [145]) (rv_pc% KA.fromPtr [146]) 8#12 10 31 r2 (KA.stackTop - 0x38) len
    (by rw [a1]; decide +kernel) (BootWindow.ram (by decide +kernel)) (by decide +kernel)
    (by rw [a1]; exact translate cpu hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
  rw [show r2.get 11 = linearVA blob from ho.ptr] at s0
  rw [show r2.get 31 = BitVec.setWidth 64 (word h 1) from ho.len] at s1
  rw [← show r2 = magicReg r from RegMap.set_set_same _ _ _ _, ← fill_zero h w, ← fill_done h w]
  unfold storeRows
  refine step (pc' := (rv_pc% KA.fromPtr [135])) hc
    (field_exec cpu c hc _ _ r ho.out h w ptr len F G 24 13 2 0
      (by rw [show r.get 13 = _ from ho.field2]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [136])) hc
    (field_exec cpu c hc _ _ r ho.out h w ptr len F G 28 14 3 1
      (by rw [show r.get 14 = _ from ho.field3]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [137])) hc
    (field_exec cpu c hc _ _ r ho.out h w ptr len F G 32 15 4 2
      (by rw [show r.get 15 = _ from ho.field4]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [138])) hc
    (field_exec cpu c hc _ _ r ho.out h w ptr len F G 36 16 5 3
      (by rw [show r.get 16 = _ from ho.field5]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [139])) hc
    (regWrite (execSpecF_lui cpu _ c _ _ 0xd00e0 13 (by decide) r) 0xffffffffd00e0000
      (by decide +kernel)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [140])) hc
    (field_exec cpu c hc _ _ r1 ho.out h w ptr len F G 40 7 6 4
      (by rw [show r1.get 7 = _ from ho.field6]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [141])) hc
    (field_exec cpu c hc _ _ r1 ho.out h w ptr len F G 44 17 7 5
      (by rw [show r1.get 17 = _ from ho.field7]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [142])) hc
    (field_exec cpu c hc _ _ r1 ho.out h w ptr len F G 48 6 8 6
      (by rw [show r1.get 6 = _ from ho.field8]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [143])) hc
    (field_exec cpu c hc _ _ r1 ho.out h w ptr len F G 52 5 9 7
      (by rw [show r1.get 5 = _ from ho.field9]; exact truncate_u _)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [144])) hc
    (regWrite (execSpecF_addi cpu _ c _ _ 0xeed 13 13 (by decide) r1) 0xffffffffd00dfeed
      (by simp +decide [r1, RegMap.get])) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [145]))
    (P' := iprop(gprFile cpu r2 ∗ F ∗ G ∗ result (linearVA blob) len (fill h w 8))) hc (s0.memAccess ?_) ?_
  · unfold result
    iintro ⟨HF, HG, Hp, Hl, Hw⟩
    iframe Hp
    iintro Hp
    iframe HF HG Hp Hl Hw
  refine step (pc' := (rv_pc% KA.fromPtr [146]))
    (P' := iprop(gprFile cpu r2 ∗ F ∗ G ∗ result (linearVA blob) (BitVec.setWidth 64 (word h 1)) (fill h w 8)))
    hc (s1.memAccess ?_) ?_
  · unfold result
    iintro ⟨HF, HG, Hp, Hl, Hw⟩
    iframe Hl
    iintro Hl
    iframe HF HG Hp Hl Hw
  refine step (pc' := (rv_pc% KA.fromPtr [147])) hc
    (field_exec cpu c hc _ _ r2 ho.out h w _ _ F G 16 13 0 8
      (by rw [ha.magic, show r2.get 13 = 0xffffffffd00dfeed by rfl]; decide +kernel)) ?_
  refine step (pc' := (rv_pc% KA.fromPtr [148])) hc
    (field_exec cpu c hc _ _ r2 ho.out h w _ _ F G 20 12 1 9
      (by rw [show r2.get 12 = sizeValue h from ho.total]; exact size_low h)) ?_
  exact done cpu _ _ _

end M0.Rust.Fdt
