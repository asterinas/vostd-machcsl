import M0.Runtime.Metadata.Mark.Loop.Spec
import M0.Runtime.Metadata.Mark.Call.Link
import M0.Runtime.Metadata.Mark.Select.Link

/-! Route the selected entry and advance the cursor. The branch on
the end pointer is shared by successful calls and unclaimed records. -/
namespace M0.Runtime.Metadata.Mark.Loop
open MachCSL M0.Early M0.Mapped Allocation Borrow Pools M0.Regions.Normalize
open FrameMeta (metaSP)
open Cursors (afterMetadata)
open Iris

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2}
    {b : BootConfig} {c : Cursors} {done : List Kind} {i n : Nat}
    {r : FreeRAM} {s t u : State} {first : Bool}

abbrev Path (GF : BundledGFunctors) [MachGS hlc GF] (cpu : CPU) (cfg : MConf)
    (b : BootConfig) (rsw : Nat → BitVec 2) (pc : PAddr) (s : State) (pf : PAddr) (t : State) :=
  Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg pc (s.own cpu) rows pf (t.own cpu)

omit [Board] [BootWindow] [CurCtx] in
private theorem sub (j : Call.Job) : Call.rows j ⊆ rows := by
  intro a h
  apply List.mem_append_right
  cases j with
  | dtb => exact List.mem_append_left _ h
  | kernel => exact List.mem_append_right _ (List.mem_append_left _ h)
  | unknown => exact List.mem_append_right _ (List.mem_append_right _ h)

omit [BootWindow] in
theorem join {pc mid pf : PAddr} {cpu : CPU}
    (h : Path GF cpu cfg b rsw pc s mid u) (k : Path GF cpu cfg b rsw mid u pf t) :
    Path GF cpu cfg b rsw pc s pf t :=
  Replay.Program.embedTransition (h.append k) fun _ hit => (List.mem_append.mp hit).elim id id

theorem inspect (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (j : Fin (layoutFor b).regions.length)
    (h : StateAt b c done (j.val+1) first s) (tag : first → (layoutFor b).regions[j].tag = 8) :
    ∃ t, Path GF cpu cfg b rsw Start.loopPC s
        (Select.dest (Track.region b).start (layoutFor b).regions[j]) t ∧
      Select.Post j.val (Track.region b).start (layoutFor b).regions[j] s t := by
  obtain ⟨regs,mode⟩ := h.live (Nat.zero_lt_succ _)
  obtain ⟨t,route,post⟩ := Select.run (Select.ready p h.stock.table h.stock.published
    h.stock.jump j regs h.info mode tag)
  exact ⟨t,Replay.Program.embedTransition
    ((route.right Select.more).path cpu hc bank (Tree.access cpu hc b rsw))
    (fun _ hit => List.mem_append_left _ hit),post⟩

theorem advance (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (regs : Registers s.regs i) (bound : i ≤ capacity) (stock : Stock b c done s.mem)
    (sp : s.regs.get 2 = metaSP) (info : s.regs.get 9 = Select.point) :
    ∃ t, Path GF cpu cfg b rsw Select.nextPC s (Select.resume i) t ∧ Post b c done i s t := by
  have h := (Route.exactRun (Select.again (s := s) regs bound)).left Select.sites
  refine ⟨_,Replay.Program.embedTransition (h.path cpu hc bank (Tree.access cpu hc b rsw))
    (fun _ hit => List.mem_append_left _ hit),⟨stock,sp,info,fun _ => ⟨?_,rfl⟩⟩,rfl,.same rfl⟩
  exact ⟨regs.base,regs.jumps,regs.limit,regs.mask,regs.endp⟩

theorem usable (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (j : Fin (layoutFor b).regions.length)
    (h : StateAt b c done (j.val+1) first s) (tag : (layoutFor b).regions[j].tag = 8) :
    ∃ t, Path GF cpu cfg b rsw Start.loopPC s (Select.resume j.val) t ∧
      Post b c done j.val s t := by
  obtain ⟨u,path,out⟩ := inspect (rsw := rsw) cpu hc bank p j h (fun _ => tag)
  have lt := usableActive p (List.getElem_mem (l := (layoutFor b).regions) j.isLt) tag
  have dest : Select.dest (Track.region b).start (layoutFor b).regions[j] = Select.nextPC := by
    rw [Select.dest,ite_eq_left (show (Track.region b).start < Select.stop (layoutFor b).regions[j] from lt),tag]; rfl
  rw [dest] at path
  have fits := Nat.le_trans (Nat.le_of_lt j.isLt) h.stock.table.fits
  obtain ⟨t,back,post⟩ := advance (rsw := rsw) (s := u) cpu hc bank (out.active lt).toRegisters
    fits (show Stock b c done u.mem by rw [out.mem]; exact h.stock) (out.sp.trans h.sp) out.info
  exact ⟨t,join path back,post.toStateAt,post.gp.trans out.gp,
    (Preserved.same out.mem).trans post.preserved⟩

theorem visit (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (supply : Captured.Supply b c r) (pages : Cursors.Progress (afterMetadata b) c n)
    (j : Fin (layoutFor b).regions.length) (job : Call.Job)
    (h : StateAt b c done (j.val+1) false s) (tag : (layoutFor b).regions[j].tag = job.tag)
    (new : job.kind ∉ done) (en : enabled b job.kind) :
    ∃ t, Path GF cpu cfg b rsw Start.loopPC s (Select.resume j.val) t ∧
      Post b c (job.kind :: done) j.val s t := by
  obtain ⟨u,path,out⟩ := inspect (rsw := rsw) cpu hc bank p j h (by simp)
  have type : classify (layoutFor b).regions[j].tag = some job.kind := by
    rw [tag]; cases job <;> rfl
  have mem : (layoutFor b).regions[j] ∈ (layoutFor b).regions := List.getElem_mem _
  have lt : (Track.region b).start < Select.stop (layoutFor b).regions[j] :=
    (active p mem type).mpr en
  have dest : Select.dest (Track.region b).start (layoutFor b).regions[j] = Call.pc job := by
    rw [Select.dest,ite_eq_left lt,tag]; rfl
  rw [dest] at path
  have entry : Call.Ready b c done job j.val (layoutFor b).regions[j] u :=
    ⟨out.active lt,by rw [out.mem]; exact h.stock,out.sp.trans h.sp,out.info,
     clipped p mem type,en,new⟩
  obtain ⟨v,run,claimed⟩ := Call.path (rsw := rsw) cpu hc bank p cov ram supply pages entry
  have fits := Nat.le_trans (Nat.le_of_lt j.isLt) h.stock.table.fits
  obtain ⟨t,back,post⟩ := advance (rsw := rsw) (s := v) cpu hc bank claimed.toRegisters
    fits claimed.stock claimed.sp claimed.info
  exact ⟨t,join (join path (Replay.Program.embedTransition run (sub job))) back,post.toStateAt,
    post.gp.trans (claimed.gp.trans out.gp),
    ((Preserved.same out.mem).trans claimed.preserved).trans post.preserved⟩

theorem stop (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b)
    (h : StateAt b c done 1 false s) (no : ¬ enabled b .unknown) :
    ∃ t, Path GF cpu cfg b rsw Start.loopPC s Start.exitPC t ∧ Post b c done 0 s t := by
  let j : Fin (layoutFor b).regions.length := ⟨0,by change 0 < 6; decide⟩
  obtain ⟨t,path,post⟩ := inspect (rsw := rsw) cpu hc bank p j h (by simp)
  have mem : (layoutFor b).regions[j] ∈ (layoutFor b).regions := List.getElem_mem _
  have lt : ¬ (Track.region b).start < Select.stop (layoutFor b).regions[j] :=
    fun lt => no ((active p mem (k := .unknown) rfl).mp lt)
  rw [Select.dest,ite_eq_right lt] at path
  exact ⟨t,path,⟨by rw [post.mem]; exact h.stock,post.sp.trans h.sp,post.info,by simp⟩,
    post.gp,Preserved.same post.mem⟩

end M0.Runtime.Metadata.Mark.Loop
