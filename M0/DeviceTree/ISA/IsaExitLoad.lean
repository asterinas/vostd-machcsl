import M0.DeviceTree.ISA.IsaExitResult

/-! The read-only portions of the ISA initializer's final path. The
two bit sets are carried as arbitrary words. The epilogue restores its
registers across the boundary between the two boot stack spans. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc.IsaExit
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.View M0.Runtime.Geometry M0.Runtime.Allocation M0.Runtime.Report
open M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

private def loadSites : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.extensionInit [610]),(rv_pc% KA.extensionInit [614])] ++
  rv_sites% KA.initSnapshot [(rv_pc% KA.extensionInit [643]),(rv_pc% KA.extensionInit [648])] ++
  rv_sites% KA.initSnapshot [(rv_pc% KA.extensionInit [667]),(rv_pc% KA.extensionInit [673])]

private theorem loadFlat :
    program.flatten [pc,(rv_pc% KA.extensionInit [643]),(rv_pc% KA.extensionInit [667])] = some loadSites := by kernel_rfl

private def loads (x y : PAddr) : Memory :=
  [Metadata.slot Logger.logPA 1 0,Metadata.slot KernelInit.Isa.flagPA 4 0,
   Metadata.slot lo 8 x,Metadata.slot hi 8 y]

structure Ready (r : RegMap) (x y : PAddr) : Prop where
  sp : r.get 2 = KernelInit.frameSP
  ra : r.get 1 = KernelInit.Isa.resumePC
  addr : r.get 10 = KA.isaExtensions
  low : r.get 11 = x
  high : r.get 12 = y

private def fetch (a va x : PAddr) := Load.extend .ld
  ((Metadata.slot a 8 x).read (physical va) 8)

private theorem fetch_eq {a va x : PAddr} (h : physical va = a) : fetch a va x = x := by
  rw [fetch,h,Span.read,show (Metadata.slot a 8 x).offset a = 0 by
    change a.toNat - a.toNat = 0
    exact Nat.sub_self _]
  exact pack_eq x

private theorem test (r : RegMap) (x y : PAddr) :
    ∃ t, Early.run pc ⟨r.set 2 KernelInit.frameSP,loads x y⟩ loadSites = some (KA.isaSlow,t) ∧
      Ready t.regs x y := by
  have eq : obligations (fun _ => false) KA.isaSlow
      (fun t => if checkWord (t.regs.get 2) KernelInit.frameSP &&
        checkWord (t.regs.get 1) KernelInit.Isa.resumePC && checkWord (t.regs.get 10) KA.isaExtensions
        then t.regs.get 11 = x ∧ t.regs.get 12 = y else False)
      pc ⟨r.set 2 KernelInit.frameSP,loads x y⟩ loadSites =
      (fetch lo (KernelInit.frameSP+0x80) x = x ∧ fetch hi (KernelInit.frameSP+0x88) y = y) := by kernel_rfl
  obtain ⟨t,h,e⟩ := Conditions.sound (Eq.mpr eq ⟨fetch_eq (by decide +kernel),fetch_eq (by decide +kernel)⟩)
  split at e
  case isFalse => contradiction
  rename_i he
  simp only [Bool.and_eq_true,checkWord_eq] at he
  exact ⟨t,h,he.1.1,he.1.2,he.2,e.1,e.2⟩

variable {b : BootConfig} {s : State} {m : Memory} {r : RegMap}

private theorem liftRead {localMem : Memory} {src dst : PAddr} {pcs : List PAddr}
    {xs : List Site} {t : State} (p : Plan b allowHigh)
    (sep : View.separated m) (small : View.separated localMem) (sub : Submem localMem m)
    (bk : View.backed imageBank localMem) (flat : program.flatten pcs = some xs)
    (pure : xs.all (fun i => Return.noStore i.act) = true)
    (exec : Early.run src ⟨r,localMem⟩ xs = some (dst,t)) :
    program.run b.ram src ⟨r,m⟩ pcs.length = some (dst,⟨t.regs,m⟩) := by
  have route := View.sites_bank (Return.backing p.image bk) exec
  obtain ⟨⟨q,u⟩,large,eq,_⟩ := simulation.block b.ram src xs (s := ⟨r,localMem⟩) (t := ⟨r,m⟩)
    ⟨rfl,relate small sep sub⟩ route
  have same : u = m := Return.readOnly pure large
  change t.regs = q at eq
  subst u q
  exact Replay.Program.of_sites flat large

theorem load (p : Plan b allowHigh) (h : Source b s) :
    ∃ q x y, program.run b.ram pc s 3 = some (KA.isaSlow,⟨q,s.mem⟩) ∧
      bootGP q ∧ Ready q x y ∧ Word s.mem lo 8 x ∧ Word s.mem hi 8 y := by
  obtain ⟨x,hx⟩ := hasInside (a := lo) (n := 8) h.stack (by unfold Interval.inside; decide +kernel)
  obtain ⟨y,hy⟩ := hasInside (a := hi) (n := 8) h.stack (by unfold Interval.inside; decide +kernel)
  have test' := test s.regs x y
  rw [set_known _ _ _ h.sp] at test'
  obtain ⟨t,exec,post⟩ := test'
  have sub : Submem (loads x y) s.mem := by
    intro u hu
    simp only [loads,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact Metadata.extract h.level
    · exact Metadata.extract h.flag
    · exact Metadata.extract hx
    exact Metadata.extract hy
  have eq : (loads x y).map area = (loads 0 0).map area := rfl
  have ss : View.separated (loads x y) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (loads x y) := by unfold View.backed; rw [eq]; decide +kernel
  have gp := Early.run_preserves (k := 3) (by decide +kernel) exec
  exact ⟨_,x,y,liftRead p h.space.sep ss sub bk loadFlat (by decide +kernel) exec,
    gp.trans h.gp,post,hx,hy⟩


private def restoreSites : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.extensionInit [673]),(rv_pc% KA.extensionInit [674]),
    (rv_pc% KA.extensionInit [648]),(rv_pc% KA.extensionInit [663])]

private theorem restoreFlat : program.flatten [KernelInit.Isa.resumePC,(rv_pc% KA.extensionInit [648])] =
    some restoreSites := by kernel_rfl

private def restores (xs ys : Bytes) : Memory :=
  [Metadata.slot saved 8 Allocator.callPC,⟨savePA,0x20,ys⟩,⟨initStackPA+0x3ee8,0x40,xs⟩]

theorem restore (p : Plan b allowHigh) (space : Space b m) (sp : r.get 2 = KernelInit.frameSP)
    (gp : bootGP r) (ra : Word m saved 8 Allocator.callPC) :
    ∃ q, program.run b.ram KernelInit.Isa.resumePC ⟨r,m⟩ 2 = some (Allocator.callPC,⟨q,m⟩) ∧
      q.get 2 = KernelInit.linked.second ∧ bootGP q := by
  obtain ⟨xs,hx⟩ := View.take (base := initStackPA+0x3ee8) (n := 0x40)
    (Buffers.inside space.low (by unfold Interval.inside; decide +kernel))
  obtain ⟨ys,hy⟩ := View.take (base := savePA) (n := 0x20)
    (Buffers.inside space.high (by unfold Interval.inside; decide +kernel))
  have check : obligations (fun _ => false) Allocator.callPC
      (fun u => checkWord (u.regs.get 2) KernelInit.linked.second = true)
      KernelInit.Isa.resumePC ⟨r.set 2 KernelInit.frameSP,restores xs ys⟩ restoreSites = (true = true) := by
    kernel_rfl
  rw [set_known _ _ _ sp] at check
  obtain ⟨t,exec,hsp⟩ := Conditions.sound (Eq.mpr check rfl)
  have sub : Submem (restores xs ys) m := by
    intro u hu
    simp only [restores,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact Metadata.extract ra
    · exact hy
    exact hx
  have eq : (restores xs ys).map area = (restores (fun _ => 0) (fun _ => 0)).map area := rfl
  have ss : View.separated (restores xs ys) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (restores xs ys) := by unfold View.backed; rw [eq]; decide +kernel
  have same := Early.run_preserves (k := 3) (by decide +kernel) exec
  exact ⟨_,liftRead p space.sep ss sub bk restoreFlat (by decide +kernel) exec,
    (checkWord_eq _ _).mp hsp,same.trans gp⟩

end M0.Runtime.Reloc.IsaExit
