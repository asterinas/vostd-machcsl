import M0.DeviceTree.ISA.IsaExitLoad

/-! Publication of the two ISA bit sets by the real Once slow path.
The LR/SC block reuses the existing retry proof. This path owns only
the return slot, both output words and the four-byte lock. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc.IsaExit
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.View M0.Runtime.Geometry M0.Runtime.Allocation M0.Runtime.Report
open M0.Runtime.Geometry.Conditions
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

private def enterSites : List Site := rv_sites% KA.initSnapshot [KA.isaSlow,KA.isaSlow+0xe]
private def publishSites : List Site :=
  rv_sites% KA.initSnapshot [KA.isaSlow+0x2e,KA.isaSlow+0x36,KA.isaSlow+0x6e,KA.isaSlow+0x82]

private theorem enterFlat : program.flatten [KA.isaSlow] = some enterSites := by kernel_rfl
private theorem publishFlat :
    program.flatten [KernelInit.Isa.testPC,KA.isaSlow+0x6e] = some publishSites := by kernel_rfl

private def work (xs ys : Bytes) : Memory :=
  [⟨temp,8,xs⟩,⟨payload,16,ys⟩,Metadata.slot KernelInit.Isa.flagPA 4 0]

private def held (xs ys : Bytes) : Memory :=
  [(Span.mk temp 8 xs).set (physical (KernelInit.Isa.sp+8)) 8 (some KernelInit.Isa.resumePC),⟨payload,16,ys⟩,
   Metadata.slot KernelInit.Isa.flagPA 4 0]

private def locked (xs ys : Bytes) : Memory :=
  Allocation.put KernelInit.Isa.flagPA 4 1 (held xs ys)

private def initial (r : RegMap) (x y : PAddr) : RegMap :=
  ((((r.set 2 KernelInit.frameSP).set 1 KernelInit.Isa.resumePC).set 10 KA.isaExtensions).set 11 x).set 12 y

private def prepared (r : RegMap) : RegMap :=
  (((r.set 2 KernelInit.Isa.sp).set 13 KernelInit.Isa.flag).set 14 255).set 15 1

private theorem enter (r : RegMap) (x y : PAddr) (xs ys : Bytes) :
    let q := initial r x y
    Early.run KA.isaSlow ⟨q,work xs ys⟩ enterSites =
      some (KernelInit.Isa.acquirePC,⟨prepared q,held xs ys⟩) := by dsimp only; kernel_rfl

private theorem claim (bank : RamBank) (r : RegMap) (xs ys : Bytes) :
    program.step bank KernelInit.Isa.acquirePC ⟨prepared r,held xs ys⟩ =
      some (KernelInit.Isa.testPC,⟨KernelInit.Isa.acquired (prepared r),locked xs ys⟩) := by
  kernel_rfl

private def written (x y : PAddr) (t : State) :=
  if checkWord (t.regs.get 2) KernelInit.frameSP then
    match t.mem with
    | _ :: d :: f :: _ =>
      if checkWord d.base payload && d.len == 16 && checkWord f.base KernelInit.Isa.flagPA &&
         f.len == 4 && read f.bytes 0 4 == 2 then read d.bytes 0 8 = x ∧ read d.bytes 8 8 = y
      else False
    | _ => False
  else False

private theorem result (r : RegMap) (x y : PAddr) (xs ys : Bytes) :
    obligations (fun _ => false) KernelInit.Isa.resumePC (written x y) KernelInit.Isa.testPC
      ⟨KernelInit.Isa.acquired (prepared (initial r x y)),locked xs ys⟩ publishSites =
      (pack x = x ∧ pack y = y) := by kernel_rfl


private theorem publishRaw {b : BootConfig} {r : RegMap} {x y : PAddr} (p : Plan b allowHigh)
    (ready : Ready r x y) (xs ys : Bytes) :
    ∃ t, program.run b.ram KA.isaSlow ⟨r,work xs ys⟩ 4 = some (KernelInit.Isa.resumePC,t) ∧
      t.regs.get 3 = r.get 3 ∧ written x y t := by
  have same : initial r x y = r := by
    rw [initial,set_known _ _ _ ready.sp,set_known _ _ _ ready.ra,set_known _ _ _ ready.addr,
        set_known _ _ _ ready.low,set_known _ _ _ ready.high]
  have firstRun := enter r x y xs ys
  dsimp only at firstRun
  rw [same] at firstRun
  have claimRun := claim b.ram r xs ys
  have test := result r x y xs ys
  rw [same] at test
  obtain ⟨u,exec,post⟩ := Conditions.sound (Eq.mpr test ⟨pack_eq x,pack_eq y⟩)
  have shape : (work xs ys).map area = (work (fun _ => 0) (fun _ => 0)).map area := rfl
  have bk : View.backed imageBank (work xs ys) := by unfold View.backed; rw [shape]; decide +kernel
  have bp : View.backed imageBank (locked xs ys) := by
    unfold View.backed
    rw [show (locked xs ys).map area = (work xs ys).map area by kernel_rfl,shape]
    decide +kernel
  have a := Replay.Program.of_sites enterFlat (View.sites_bank (Return.backing p.image bk) firstRun)
  have d := Replay.Program.of_sites publishFlat (View.sites_bank (Return.backing p.image bp) exec)
  have gp := Early.run_preserves (k := 3) (by decide +kernel) exec
  exact ⟨_,Allocation.transfer a (Allocation.first claimRun d),gp,post⟩


private theorem inspect {s t : State} {x y : PAddr} (rel : simulation.holds s t)
    (h : written x y s) :
    t.regs.get 2 = KernelInit.frameSP ∧ Word t.mem KernelInit.Isa.flagPA 4 2 ∧
      Word t.mem payload 8 x ∧ Word t.mem (payload+8) 8 y := by
  unfold written at h
  split at h
  case isFalse => contradiction
  rename_i sp
  split at h
  case h_2 => contradiction
  rename_i v d f rest eq
  split at h
  case isFalse => contradiction
  rename_i valid
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨bd,nd⟩,bf⟩,nf⟩,vf⟩ := valid
  have data : hasSpan t.mem d := M0.Runtime.Geometry.Normalize.output rel.2 (by rw [eq]; simp)
  have flag : hasSpan t.mem f := M0.Runtime.Geometry.Normalize.output rel.2 (by rw [eq]; simp)
  refine ⟨by rw [← rel.1]; exact (checkWord_eq _ _).mp sp,?_,?_,?_⟩
  · rw [View.field rel.2.2.1 flag (by simp only [Span.covers,bf,nf]; decide +kernel)]
    simpa only [Span.read,Span.offset,bf,Nat.sub_self] using vf
  · rw [View.field rel.2.2.1 data (by simp only [Span.covers,bd,nd]; decide +kernel)]
    simpa only [Span.read,Span.offset,bd,Nat.sub_self] using h.1
  · rw [View.field rel.2.2.1 data (by simp only [Span.covers,bd,nd]; decide +kernel)]
    simpa only [Span.read,Span.offset,bd,show (payload+8).toNat - payload.toNat = 8 by decide +kernel] using h.2

private theorem outsideWork {a : PAddr} {n : Nat} {xs ys : Bytes} (h : Stable a n) :
    View.outside (work xs ys) a n := by
  intro d hd
  simp only [work,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact h.1
  · change M0.apart payload 16 a n
    have hp := h.2
    unfold M0.apart at *
    omega
  change M0.apart KernelInit.Isa.flagPA 4 a n
  have hp := h.2
  have : KernelInit.Isa.flagPA.toNat = payload.toNat + 16 := by decide +kernel
  unfold M0.apart at *
  omega

structure Published (m : Memory) (x y : PAddr) (t : State) : Prop where
  sp : t.regs.get 2 = KernelInit.frameSP
  gp : bootGP t.regs
  flag : Word t.mem KernelInit.Isa.flagPA 4 2
  low : Word t.mem payload 8 x
  high : Word t.mem (payload+8) 8 y
  keep : ∀ {a n v}, Word m a n v → Stable a n → Word t.mem a n v

theorem publish {b : BootConfig} {r : RegMap} {m : Memory} {x y : PAddr} (p : Plan b allowHigh)
    (ready : Ready r x y) (gp : bootGP r) (space : Space b m)
    (stack : View.available m ⟨initStackPA.toNat,initStackSize⟩)
    (flag : Word m KernelInit.Isa.flagPA 4 0) :
    ∃ t, program.run b.ram KA.isaSlow ⟨r,m⟩ 4 = some (KernelInit.Isa.resumePC,t) ∧
      Published m x y t := by
  obtain ⟨xs,hx⟩ := View.take (base := temp) (n := 8)
    (Buffers.inside stack (by unfold Interval.inside; decide +kernel))
  obtain ⟨ys,hy⟩ := View.take (base := payload) (n := 16)
    (by
      -- The linker can place the ISA payload on either side of the Once cell.
      first
      | exact Buffers.inside space.bss (by unfold Interval.inside; decide +kernel)
      | exact Buffers.inside space.after (by unfold Interval.inside; decide +kernel))
  have sub : Submem (work xs ys) m := by
    intro u hu
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact hx
    · exact hy
    exact Metadata.extract flag
  have ss : View.separated (work xs ys) := by
    unfold View.separated
    rw [show (work xs ys).map area = (work (fun _ => 0) (fun _ => 0)).map area by rfl]
    decide +kernel
  obtain ⟨u,exec,unchanged,values⟩ := publishRaw p ready xs ys
  have start : simulation.holds ⟨r,work xs ys⟩ ⟨r,m⟩ := ⟨rfl,relate ss space.sep sub⟩
  obtain ⟨t,out,rel,fr,_⟩ := View.run start exec
  obtain ⟨sp,hf,lo,hi⟩ := inspect rel values
  refine ⟨_,out,sp,by rw [← rel.1]; exact unchanged.trans gp,hf,lo,hi,?_⟩
  intro a n v h stable
  exact fr (outsideWork stable) h

end M0.Runtime.Reloc.IsaExit
