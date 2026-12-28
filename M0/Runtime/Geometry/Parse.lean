import M0.Runtime.Geometry.CollectStart

/-! Enter parse_memory_regions with the boot-time DTB physical
address. The saved frame is described by just four live words. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Parse
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Runtime.Geometry.Conditions
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def initial : List (Reg × Addr) := [(1,Publish.start),(2,Publish.stack),(8,Copy.infoDst),
  (9,Publish.flag),(10,Collect.output),(18,KA.sp-0x180)]

def prepared : List (Reg × Addr) := [(2,frameSP),(9,Collect.output),(10,Regions.source),
  (11,Regions.limit),(22,frameSP+0x3020)]

def frame (xs : Bytes) : Span := ⟨Return.top,0x78,xs⟩

def Stable (a : PAddr) (n : Nat) := apart Return.top 0x78 a n
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

def check (r : RegMap) (s : State) : Prop :=
  if Reserved.known s.regs prepared then
    match s.mem with
    | [f] =>
      if checkWord f.base Return.top && f.len == 0x78 &&
        checkWord (read f.bytes 0x60 8) Publish.start &&
        checkWord (read f.bytes 0x58 8) Copy.infoDst &&
        checkWord (read f.bytes 0x50 8) Publish.flag &&
        checkWord (read f.bytes 0x48 8) (KA.sp-0x180) then
        s.regs.get 8 = r.get 11 ∧ s.regs.get 19 = r.get 19
      else False
    | _ => False
  else False

private theorem computed (r : RegMap) (xs : Bytes) :
    obligations (fun _ => false) Regions.fillPC (check r) entry
      ⟨Reserved.update r initial,[frame xs]⟩ Regions.prologue =
      (applyWord (· + ·) 0#64 (r.get 11) = r.get 11 ∧ r.get 19 = r.get 19) := by kernel_rfl

private theorem flat : program.flatten [entry] = some Regions.prologue := by kernel_rfl

structure Source (b : BootConfig) (s : State) : Prop where
  sep : View.separated s.mem
  lo : View.available s.mem Buffers.deep
  hi : View.available s.mem Geometry.Normalize.high
  gp : bootGP s.regs
  initial : Reserved.known s.regs Parse.initial = true
  dtb : s.regs.get 11 = b.dtb
  dtb19 : s.regs.get 19 = b.dtb

structure Frame (b : BootConfig) (m : Memory) (t : State) : Prop where
  prepared : Reserved.known t.regs Parse.prepared = true
  dtb : t.regs.get 8 = b.dtb
  dtb19 : t.regs.get 19 = b.dtb
  gp : bootGP t.regs
  links : Return.Links t.mem
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem field {m : Memory} {s : Span} {j : Nat} {v : PAddr}
    (sep : View.separated m) (has : hasSpan m s) (h : s.base = Return.top) (n : s.len = 0x78)
    (val : read s.bytes j 8 = v) (off : j+8 ≤ 0x78 := by decide +kernel) :
    Report.Word m (Return.slot Return.top j) 8 v := by
  have top : Return.top.toNat + 0x78 < 2^64 := by decide +kernel
  have eq : (Return.slot Return.top j).toNat = Return.top.toNat+j := by
    rw [Return.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have hit : s.covers (Return.slot Return.top j) 8 = true := by
    apply inside_iff.mp
    simp only [Interval.inside,area,h,n]
    omega
  rw [View.field sep has hit]
  simpa only [Span.read,Span.offset,h,eq,Nat.add_sub_cancel_left] using val

private theorem output {r : RegMap} {u t : State} (q : simulation.holds u t) (h : check r u) :
    Reserved.known t.regs prepared = true ∧ t.regs.get 8 = r.get 11 ∧
      t.regs.get 19 = r.get 19 ∧ Return.Links t.mem := by
  unfold check at h
  split at h
  case isFalse => contradiction
  rename_i pr
  split at h
  case h_2 => contradiction
  rename_i f eq
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,n⟩,ra⟩,info⟩,flag⟩,tail⟩ := ok
  have hf : hasSpan t.mem f :=
    M0.Runtime.Geometry.Normalize.output q.2 (by rw [eq]; exact List.mem_cons_self)
  rw [← q.1]
  exact ⟨pr,h.1,h.2,field q.2.2.1 hf a n ra,field q.2.2.1 hf a n info,
    field q.2.2.1 hf a n flag,field q.2.2.1 hf a n tail⟩

theorem enter {b : BootConfig} {s : State} (p : Plan b allowHigh) (h : Source b s) :
    ∃ t, program.run b.ram entry s 1 = some (Regions.fillPC,t) ∧ Frame b s.mem t := by
  obtain ⟨xs,has⟩ := View.take (base := Return.top) (n := 0x78)
    (Buffers.inside h.hi (by unfold Interval.inside; decide +kernel))
  have test := computed s.regs xs
  rw [Reserved.update_eq _ _ h.initial,applyWord_eq,BitVec.zero_add] at test
  obtain ⟨u,exec,complete⟩ := Conditions.sound (Eq.mpr test ⟨rfl,rfl⟩)
  have sub : Submem [frame xs] s.mem := by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact has
  have ss : View.separated [frame xs] := by simp [View.separated]
  have bk : View.backed imageBank [frame xs] := by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    change imageBank.base ≤ Return.top.toNat ∧ Return.top.toNat + 0x78 ≤ imageBank.limit
    decide +kernel
  have route := Replay.Program.of_sites flat (View.sites_bank (Return.backing p.image bk) exec)
  obtain ⟨t,ht,q,fr,_⟩ := View.run (s := ⟨s.regs,[frame xs]⟩) (t := s) ⟨rfl,relate ss h.sep sub⟩ route
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans h.gp
  obtain ⟨regs,x8,x19,links⟩ := output q complete
  refine ⟨t,ht,regs,x8.trans h.dtb,x19.trans h.dtb19,by rw [← q.1]; exact gp,
    links,runShape ht,?_⟩
  intro a n v old free
  apply fr _ old
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact free

end M0.Runtime.Geometry.Parse
