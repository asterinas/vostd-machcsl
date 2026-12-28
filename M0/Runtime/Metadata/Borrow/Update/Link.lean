import M0.Runtime.Metadata.Borrow.Update.Proof
import M0.Runtime.Metadata.Borrow.Walk.LevelTwo

/-! The level-two return restores the parent frame. Recover each
argument from saved registers and establish the three scratch locations
using only the live stack supplied to the walker. -/
namespace M0.Runtime.Metadata.Borrow.Update
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open FrameMeta (metaSP)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 360000

variable {s t u v y out z : State}

private theorem hasByte {m : Memory} {a : PAddr} (h : Has m a 8) : Has m a 1 := by
  induction m with
  | nil => obtain ⟨_,h⟩ := h; contradiction
  | cons span xs ih =>
    by_cases ha : span.covers a 1 = true
    · exact ⟨_,(head_word ha).mpr rfl⟩
    have miss : span.covers a 8 ≠ true := by
      intro hit
      apply ha
      simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit ⊢
      exact ⟨hit.1,Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 8) _) hit.2⟩
    obtain ⟨x,hx⟩ := h
    obtain ⟨b,hb⟩ := ih ⟨x,(cons_word miss).mp hx⟩
    exact ⟨b,(cons_word ha).mpr hb⟩

theorem readyAt {sp : PAddr} (space : Walk.StackSpace s.mem) (ptr : s.regs.get 2 = sp)
    (layout : Layout sp := by unfold M0.Runtime.Metadata.Borrow.Update.Layout; decide +kernel)
    (a : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (area sp) 8 = true :=
      by decide +kernel)
    (b : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (flagPA sp) 8 = true :=
      by decide +kernel)
    (c : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (childPA sp) 8 = true :=
      by decide +kernel) : Ready s := by
  constructor <;> rw [ptr]
  · exact layout
  · exact hasByte (space a)
  · exact hasByte (space b)
  exact space c

theorem restored {p : State} {pte : PAddr} (eq : y = Dive.enter (Dive.tested p pte))
    (done : Finish.Post y.regs s out)
    (unmarked : (pte >>> 2) &&& 0x80 = 0 := by decide +kernel) :
    out.regs.get 8 = p.regs.get 8 ∧ out.regs.get 21 = p.regs.get 21 ∧
    out.regs.get 23 = 0 ∧ out.regs.get 18 = y.regs.get 10 := by
  subst y
  refine ⟨done.saved (8,80) (by decide +kernel),done.saved (21,40) (by decide +kernel),
    ?_,done.saved (18,64) (by decide +kernel)⟩
  refine (done.saved (23,24) (by decide +kernel)).trans ?_
  exact unmarked

/-- Both walker returns produce the same PteScalar layout. -/
theorem Post.fields {pa : PAddr} (post : Post out z) (kind : out.regs.get 21 = 1)
    (flag : out.regs.get 23 = 0) (page : out.regs.get 18 = pa) :
    PadIntegral.Read imageBank z.mem (z.regs.get 10) 1 1 ∧
    PadIntegral.Read imageBank z.mem (z.regs.get 10+1) 1 0x40 ∧
    PadIntegral.Read imageBank z.mem (z.regs.get 10+8) 8 pa := by
  refine ⟨?_,?_,page ▸ post.page⟩
  · have h := post.first
    rw [tag,kind] at h
    exact h
  have h := post.second
  rw [flags,flag] at h
  exact h

theorem packed (call : Dive.Post t u) (walk : Walk.Post u v)
    (second : Dive.Second v y) (done : Finish.Post y.regs s out) (post : Post out z) : Args z := by
  obtain ⟨level,kind,flag,page⟩ := restored second.state done
  rw [Walk.atPointer,Skip.keeps,walk.regs] at level kind
  have lvl : out.regs.get 8 = 3 := level.trans call.level
  have tagVal : out.regs.get 21 = 1 := kind
  rw [second.root] at page
  obtain ⟨variant,attrs,pa⟩ := post.fields tagVal flag page
  refine ⟨post.ptr,post.level.trans lvl,post.ret,variant,attrs,pa,?_⟩
  rw [post.regs]
  exact (done.saved (19,56) (by decide +kernel)).trans second.cursor

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (h : Ready s) :
    (contract (GF := GF) cpu s).Valid phys (T cpu) cpu cfg := by
  obtain ⟨t,exec,post⟩ := run h
  have path := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ exec
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

theorem fromFinish (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (space : Walk.StackSpace out.mem)
    (ptr : out.regs.get 2 = metaSP + (-224) + (-96) + (-96)) :
    path (GF := GF) cpu cfg Dive.returnPC (out.own cpu) rows fromReprPC
      iprop(∃ z : State, ⌜Post out z⌝ ∗ z.own cpu) :=
  valid cpu hc bank (readyAt space ptr)

end M0.Runtime.Metadata.Borrow.Update
