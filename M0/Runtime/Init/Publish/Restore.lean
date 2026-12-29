import M0.Runtime.Init.Publish.Rows

/-! Both return addresses come from their saved stack slots. The
initializer returns a pointer to the now-published EarlyBootInfo. -/

namespace M0.Publish
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped
open M0.Rust.PostFdt

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def saved (w : Nat → Addr) (i : Nat) : Addr :=
  if i = 8 then (rv_pc% KA.infoOnce [14]) else if i = 7 then Copy.infoDst else w i

def outer (v : Nat → Addr) (i : Nat) : Addr := if i = 1 then caller else v i

def restored (r : RegMap) (w v : Nat → Addr) : RegMap :=
  let r := ((r.set 2 stack).set 10 (applyWord (· + ·) 0 (r.get 8))).set 11 0x3000
  let r := ((r.set 11 0x2f10).set 2 (KA.sp - 0x280)).set 1 (rv_pc% KA.infoOnce [14])
  let r := ((r.set 8 Copy.infoDst).set 9 (w 6)).set 18 (w 5)
  let r := ((r.set 19 (w 4)).set 20 (w 3)).set 21 (w 2)
  let r := ((r.set 22 (w 1)).set 23 (w 0)).set 2 (KA.sp - 0x90)
  let r := ((r.set 10 Copy.infoDst).set 1 caller).set 8 (v 0)
  r.set 2 Rust.stackVA

def slots (w v : Nat → Addr) := series savePA 9 w ++ series outerPA 2 v

theorem restore_check (r : RegMap) (w v : Nat → Addr) (hs : r.get 2 = stack)
    (h8 : w 8 = (rv_pc% KA.infoOnce [14])) (h7 : w 7 = Copy.infoDst) (h1 : v 1 = caller) :
    Mapped.run popPC ⟨r, slots w v⟩ pop =
      some (caller, ⟨restored r w v, slots w v⟩) := by
  have hw : saved w = w := by
    funext i
    unfold saved
    split <;> first | subst i; exact h8.symm | split <;> first | subst i; exact h7.symm | rfl
  have hv : outer v = v := by
    funext i
    unfold outer
    split
    · subst i; exact h1.symm
    rfl
  have hr : r.set 2 stack = r := by
    rw [← hs, RegMap.get_ne _ _ (by decide), RegMap.set_self]
  have hx : Mapped.run popPC ⟨r.set 2 stack, slots (saved w) (outer v)⟩ pop =
      some (caller, ⟨restored r w v, slots (saved w) (outer v)⟩) := by
    kernel_rfl
  rw [hr, hw, hv] at hx
  exact hx

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def frames (w v : Nat → Addr) : IProp GF := iprop(words savePA 9 w ∗ words outerPA 2 v)

theorem cells (w v : Nat → Addr) :
    Block.cells (GF := GF) (slots w v) ⊣⊢ frames w v :=
  Block.cells_append (series savePA 9 w) (series outerPA 2 v)

theorem restore_path (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (w v : Nat → Addr) (hs : r.get 2 = stack)
    (h8 : w 8 = (rv_pc% KA.infoOnce [14])) (h7 : w 7 = Copy.infoDst) (h1 : v 1 = caller) :
    path (GF := GF) cpu c popPC iprop(gprFile cpu r ∗ frames w v)
      pop caller iprop(gprFile cpu (restored r w v) ∗ frames w v) :=
  (Mapped.certify cpu c hc _ _ _ _ _ (restore_check r w v hs h8 h7 h1)).consequence
    (sep_mono .rfl (cells w v).2) (sep_mono .rfl (cells w v).1)

end M0.Publish
