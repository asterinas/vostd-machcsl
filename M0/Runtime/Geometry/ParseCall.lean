import M0.Runtime.Geometry.ParseBuffers

/-! The no-initrd branch in the EarlyBootInfo caller. The DTB
pointer comes from the live x19 and is kept symbolic through the
stack prologue, buffer initialization and first memcpy. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.ParseCall
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.View M0.Runtime.Allocation M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def initial : List (Reg × Addr) := [(2,Publish.stack),(8,Copy.infoDst),(9,Publish.flag),
  (18,KA.sp-0x180),(22,KA.sp-0x110)]
def nonePA := KA.stackTop-0x110
def localMem := [Metadata.slot nonePA 8 0]

structure Source (b : BootConfig) (s : State) : Prop where
  sep : View.separated s.mem
  lo : View.available s.mem Buffers.deep
  hi : View.available s.mem Geometry.Normalize.high
  gp : bootGP s.regs
  initial : Reserved.known s.regs ParseCall.initial = true
  dtb : s.regs.get 19 = b.dtb
  args : Report.Word s.mem nonePA 8 0

private theorem flat :
    program.flatten [Args.returnPC,(rv_pc% KA.infoSlow [99])] = some Regions.sites := by kernel_rfl

private def finished (r : RegMap) (s : State) : Prop :=
  if Reserved.known s.regs Parse.initial then
    s.regs.get 11 = r.get 19 ∧ s.regs.get 19 = r.get 19
  else False

private theorem computed (r : RegMap) :
    obligations (fun _ => false) entry (finished r) Args.returnPC
      ⟨Reserved.update r initial,localMem⟩ Regions.sites =
      (applyWord (· + ·) 0#64 (r.get 19) = r.get 19 ∧ r.get 19 = r.get 19) := by kernel_rfl

theorem enter {b : BootConfig} {s : State} (plan : Plan b allowHigh) (h : Source b s) :
    ∃ q, program.run b.ram Args.returnPC s 2 = some (entry,⟨q,s.mem⟩) ∧
      Parse.Source b ⟨q,s.mem⟩ := by
  have test := computed s.regs
  rw [Reserved.update_eq _ _ h.initial,applyWord_eq,BitVec.zero_add] at test
  obtain ⟨u,exec,ok⟩ := Conditions.sound (Eq.mpr test ⟨rfl,rfl⟩)
  have sub : Submem localMem s.mem := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact Metadata.extract h.args
  have sep : View.separated localMem := by decide +kernel
  have bk : View.backed imageBank localMem := by unfold View.backed; decide +kernel
  have lifted := View.sites_bank (Return.backing plan.image bk) exec
  have rel : simulation.holds ⟨s.regs,localMem⟩ s := ⟨rfl,relate sep h.sep sub⟩
  obtain ⟨⟨q,m⟩,large,eq,_⟩ := simulation.block b.ram Args.returnPC Regions.sites rel lifted
  have same : m = s.mem := Return.readOnly (by decide +kernel) large
  subst m
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans h.gp
  unfold finished at ok
  split at ok
  case isFalse => contradiction
  rename_i hr
  change u.regs = q at eq
  subst q
  exact ⟨_,Replay.Program.of_sites flat large,h.sep,h.lo,h.hi,gp,hr,ok.1.trans h.dtb,ok.2.trans h.dtb⟩

theorem run {b : BootConfig} {s : State} (p : Plan b allowHigh) (h : Source b s) :
    ∃ t, program.run b.ram Args.returnPC s 2061 = some (Regions.returnPC,t) ∧
      Parse.Done b s.mem t := by
  obtain ⟨_,head,ready⟩ := enter p h
  obtain ⟨t,body,done⟩ := Parse.run p ready
  exact ⟨t,Allocation.transfer head body,done⟩

end M0.Runtime.Geometry.ParseCall
