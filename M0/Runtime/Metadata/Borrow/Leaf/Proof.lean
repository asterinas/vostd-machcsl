import M0.Runtime.Metadata.Borrow.Leaf.Prepare
import M0.Runtime.Metadata.Borrow.Leaf.Back
import M0.Runtime.Metadata.Borrow.PageEntry.Link
import M0.Runtime.Metadata.Borrow.Segment.Update
import MachCSL.Binary.Bind

/-! Keep the absent PTE framed until the caller regains control from
from_repr. Only the single SD consumes and updates the leaf resource. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Unwind (rootSP)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 360000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} {bank : RamBank} {a pa n word : PAddr}

private theorem storeAndTest {t u : State}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready bank s a pa n word) (arg : Prepared s t a word)
    (pte : PageEntry.Post t u a (byte word)) :
    Binary.path phys K cpu cfg storePC
      iprop(u.own cpu ∗ bytesPointsTo pa 8 (DFrac.own 1) 0)
      (Early.code store ++ Early.code test) (dest (s.regs.get 20) n)
      iprop(∃ v : State, ⌜Post s v a n⌝ ∗ v.own cpu ∗
        bytesPointsTo pa 8 (DFrac.own 1) (encoded a word)) := by
  let leaf := bytesPointsTo (GF := GF) pa 8 (DFrac.own 1) (encoded a word)
  have run := Segment.Cell.runStore (s := u) (bank := bank) (pa := pa)
    (new := encoded a word) 0 storeDecoded
    (by rw [arg.cursor pte]; exact h.access) (by rw [arg.cursor pte]; exact h.addr) pte.out
  have write := Segment.Cell.valid (post := fun v => v = u) cpu hc covered access ⟨u,run,rfl⟩
  unfold Binary.Contract.Valid at write
  dsimp only [Segment.Cell.contract] at write
  have stored : Binary.path phys K cpu cfg storePC
      iprop(u.own cpu ∗ bytesPointsTo pa 8 (DFrac.own 1) 0)
      (Early.code store) back iprop(u.own cpu ∗ leaf) := by
    refine write.consequence .rfl ?_
    unfold leaf
    iintro ⟨%v,%eq,Hv,Hp⟩
    subst v
    iframe Hv Hp
  have jump := Segment.valid (post := fun v => Post s v a n)
    cpu hc image access (returnToLoop h arg pte)
  unfold Binary.Contract.Valid at jump
  dsimp only [Segment.contract] at jump
  apply (stored.append (jump.frame leaf)).consequence .rfl
  unfold leaf
  iintro ⟨⟨%v,%post,Hv⟩,Hp⟩
  iexists v
  iframe Hv Hp
  ipureintro
  exact post

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready bank s a pa n word) :
    (contract (GF := GF) cpu s a pa n word).Valid phys K cpu cfg := by
  let empty := bytesPointsTo (GF := GF) pa 8 (DFrac.own 1) 0
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  simp only [List.append_assoc]
  refine (prepare cpu hc image access h).bindFrame empty ?_
  intro t arg
  have call := PageEntry.valid cpu hc image access arg.ready
  unfold Binary.Contract.Valid at call
  dsimp only [PageEntry.contract] at call
  rw [arg.ret] at call
  refine call.bindFrame empty ?_
  intro u pte
  exact storeAndTest cpu hc image covered access h arg pte

end M0.Runtime.Metadata.Borrow.Leaf
