import M0.Layout.PcRel
import M0.Runtime.FrameAllocator.ListId.Counter
import M0.Runtime.Metadata.Steps

/-! Reserve a list ID at any of the two probe sites or the two
post-probe sites. The returned ID is checked before it is installed. -/
namespace M0.Runtime.FrameAllocator.Insertion.Issue
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped Metadata Allocation Iris
open ListId (address counter bound)
open PadIntegral (core branch)
open Report (Word)

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

structure Code where
  setup : List Site
  amo : Row
  check : List Site
  failOff : BitVec 13

def prepared (p : PAddr) (s : State) :=
  ((s.set 12 (PcRel.upper p address)).set 12 address).set 13 1

def updated (s : State) (id : PAddr) : State :=
  ⟨s.regs.set 12 id,put counter 8 (id+1) s.mem⟩

def result (p : PAddr) (s : State) (id : PAddr) :=
  ((updated (prepared p s) id).set 13 (-3)).set 13 bound

def checkOps (p : PAddr) (failOff : BitVec 13) : List Instruction :=
  [⟨p+14,p+16,.core (.simple (.addi 13 0 0xffd))⟩,
   ⟨p+16,p+18,.core (.simple (.srli 13 13 1))⟩,
   ⟨p+18,p+22,.core (.simple (.branch .BLTU 13 12 failOff))⟩]

structure Linked (p : PAddr) (c : Code) : Prop where
  setup : ∀ s, Early.run p s c.setup imageBank = some (p+10,prepared p s)
  op : c.amo.op.ast = .AMO (.AMOADD,false,false,.Regidx 13,.Regidx 12,(8 : Nat),.Regidx 12)
  loc : CodeRange (p+10) 4
  npc : c.amo.npc (p+10) = p+14
  check : c.check.map Site.instruction = checkOps p c.failOff
  fail : (p+18+c.failOff.signExtend 64).toNat % 2 = 0

def rows (p : PAddr) (c : Code) := code c.setup ++ [(p+10,c.amo)] ++ code c.check

variable {s : State} {id p : PAddr} {c : Code}

theorem checkRun (link : Linked p c) (s : State) (safe : id.toNat < 2^63-1) :
    Early.run (p+14) (updated (prepared p s) id) c.check imageBank =
      some (p+22,result p s id) := by
  have cmp : bcond .BLTU bound id = false := by
    simp only [bcond,BitVec.ult_eq_decide,decide_eq_false_iff_not]
    change ¬bound.toNat < id.toNat
    have hi : bound.toNat = 2^63-2 := by decide +kernel
    omega
  apply Instruction.link link.check
  unfold checkOps
  erw [core 13 (-3),Borrow.Segment.shr bound (by change ((-3 : PAddr) >>> 1) = bound; decide +kernel),
    branch false link.fail (by exact cmp) rfl]
  rfl

theorem postOf (p : PAddr) (word : Word s.mem counter 8 id) :
    ListId.Post s (result p s id) id := by
  refine ⟨rfl,?_,same ⟨_,word⟩ (id+1),Writes.store _ _ _ _⟩
  intro i ok
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [result,updated,prepared,State.set,RegMap.get,
    RegMap.set_other _ _ _ _ ok.1,RegMap.set_other _ _ _ _ ok.2]

theorem path [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (link : Linked p c)
    (word : Word s.mem counter 8 id) (safe : id.toNat < 2^63-1) :
    ∃ t, Binary.path phys K cpu cfg p (s.own cpu) (rows p c) (p+22) (t.own cpu) ∧
      ListId.Post s t id := by
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (link.setup s)
  have add := ListId.incrementAt cpu hc access (p+10) c.amo 12 12 13 (s := prepared p s)
    rfl rfl word link.op link.loc
  rw [link.npc] at add
  have check := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (checkRun link s safe)
  exact ⟨_,(setup.append add).append check,postOf p word⟩

end M0.Runtime.FrameAllocator.Insertion.Issue
