import M0.Runtime.Metadata.Borrow.Descend.Proof
import M0.Runtime.Metadata.Borrow.Captured.Slot
import M0.Runtime.Metadata.Borrow.Install.Spec
import M0.Runtime.Early.Within

/-! Access the freshly cleared child through the direct map. The entry
used for the validity test is returned with all other slots available
for installing the next pointer or the final leaf. -/
namespace M0.Runtime.Metadata.Borrow.Descend
open MachCSL M0.Early M0.Mapped Allocation
open Rust.PostFdt (words)
open Reserve (Level)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {a : PAddr} {b : BootConfig} {s t u : State} {l : Level} {bank : RamBank}

theorem word (a va : PAddr) (l : Level) :
    address a va l = wordAt a (Captured.slotIndex va (shift l)) :=
  Captured.slotWord a va (shift l)

theorem table (p : Plan b) (page : Page b a) (va : PAddr) (l : Level) :
    legal (cursor a va l) 8 b.ram = true ∧ physical (cursor a va l) = address a va l := by
  have pair := Captured.tableAccess p page va (shift l)
  rw [BitVec.add_comm a Setup.direct] at pair
  exact pair.symm

theorem postAccess (p : Plan b) (page : Page b a) (post : Post s t a l) :
    legal (t.regs.get (destReg l)) 8 b.ram = true ∧
      physical (t.regs.get (destReg l)) = address a (s.regs.get 18) l := by
  rw [post.slot]
  exact table p page _ _

theorem ready (p : Plan b) (page : Page b a) (l : Level)
    (sp : s.regs.get 2 = Unwind.rootSP) (directVA : s.regs.get 8 = direct a)
    (mask : Report.Word s.mem (physical (Unwind.rootSP+80)) 8 Setup.indexMask) :
    Ready b.ram s a l := by
  obtain ⟨ok,phys⟩ := table p page (s.regs.get 18) l
  refine ⟨directVA,?_,phys,ok,?_⟩
  · rw [sp]
    exact ⟨legal_of_within p.image (by decide +kernel),mask⟩
  rw [sp,word]
  apply Or.inr
  have hi := Nat.le_of_lt (Captured.slotBound (s.regs.get 18) (shift l))
  rw [page.dstWord hi]
  have lower := page.low
  rw [p.table_eq] at lower
  exact Nat.le_trans (by decide +kernel) (Nat.le_trans lower (Nat.le_add_right _ _))

theorem afterInstall (p : Plan b) (page : Page b a) (l : Level)
    (directVA : s.regs.get 8 = direct a)
    (mask : Report.Word s.mem (physical (Unwind.rootSP+80)) 8 Setup.indexMask)
    (post : Install.Post s t a) : Ready b.ram t a l :=
  ready p page l post.sp ((post.keeps 8 (by decide)).trans directVA) (post.keep mask)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready bank s a l) : (contract (GF := GF) cpu s a l).Valid phys K cpu cfg :=
  Segment.Cell.valid cpu hc covered access (run h)

theorem fromBlock (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready bank s a l) :
    Binary.path phys K cpu cfg (Install.exitPC l)
      iprop(s.own cpu ∗ block a 4096 (fun _ => 0)) (rowsAt l) (exitPC l)
      iprop(∃ t : State, ⌜Post s t a l⌝ ∗ t.own cpu ∗ words a 512 (fun _ => 0)) := by
  have path := valid cpu hc covered access h
  unfold Binary.Contract.Valid at path
  dsimp only [contract,Segment.Cell.contract] at path
  rw [word] at path
  let i := Captured.slotIndex (s.regs.get 18) (shift l)
  let rest := iprop% ∀ x : PAddr, bytesPointsTo (GF := GF) (wordAt a i) 8 (DFrac.own 1) x -∗
    words a 512 (Captured.setWord (fun _ => 0) i x)
  have same : words (GF := GF) a 512 (Captured.setWord (fun _ => 0) i 0) ⊢
      words a 512 (fun _ => 0) := by
    rw [Captured.setWord_same (fun _ => 0) i]
  apply (path.frame rest).consequence
  · iintro ⟨Hs,Hpage⟩
    icases Captured.zeroSlot a (Captured.slotBound (s.regs.get 18) (shift l)) $$ Hpage with
      ⟨Hp,Hclose⟩
    unfold rest i
    iframe Hs Hp Hclose
  iintro ⟨⟨%t,%post,Ht,Hp⟩,Hclose⟩
  iexists t
  iframe Ht
  isplit
  · ipureintro
    exact post
  iapply same
  iapply Hclose
  iframe Hp

end M0.Runtime.Metadata.Borrow.Descend
