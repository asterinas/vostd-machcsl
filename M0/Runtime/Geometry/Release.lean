import M0.Runtime.Geometry.Info

/-! Release the EarlyBootInfo Once and return through the two saved
links. The release store is a byte store. The checked postcondition
reads the entire four-byte status word. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Release
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.View M0.Runtime.Allocation
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def sites : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.infoSlow [121]),(rv_pc% KA.infoSlow [139]),(rv_pc% KA.infoOnce [14]),KA.infoSlow]

theorem flat : program.flatten [Copy.infoRet,(rv_pc% KA.infoOnce [14])] = some sites := by kernel_rfl

def work (x y : Bytes) : Memory :=
  [Metadata.slot earlyPA 4 1,⟨savePA,72,x⟩,⟨Publish.outerPA,16,y⟩]

def footprint := (work (fun _ => 0) (fun _ => 0)).map area
def Stable (a : PAddr) (n : Nat) := ∀ q ∈ footprint, q.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

structure Source (m : Memory) : Prop where
  space : View.available m ⟨savePA.toNat,72⟩
  outer : View.available m ⟨Publish.outerPA.toNat,16⟩
  status : Report.Word m earlyPA 4 1
  link : Report.Word m (Return.slot savePA 64) 8 (rv_pc% KA.infoOnce [14])
  info : Report.Word m (Return.slot savePA 56) 8 Copy.infoDst
  caller : Report.Word m (Return.slot Publish.outerPA 8) 8 Publish.caller

def init (r : RegMap) := ((r.set 2 Publish.stack).set 8 Copy.infoDst).set 9 Publish.flag
def save (x : Bytes) := write (write x 56 8 Copy.infoDst) 64 8 (rv_pc% KA.infoOnce [14])
def outer (y : Bytes) := write y 8 8 Publish.caller

def inspect (s : State) : Option Unit :=
  match s.mem with
  | a :: _ =>
    if checkWord (s.regs.get 2) Rust.stackVA && checkWord (s.regs.get 10) Copy.infoDst &&
      checkWord a.base earlyPA && a.len == 4 && read a.bytes 0 4 == 2 then some () else none
  | _ => none

private theorem computed (r : RegMap) (x y : Bytes) :
    observe Copy.infoRet ⟨init r,work (save x) (outer y)⟩ sites Publish.caller inspect = some () := by
  kernel_rfl

structure Done (m : Memory) (t : State) : Prop where
  stack : t.regs.get 2 = Rust.stackVA
  info : t.regs.get 10 = Copy.infoDst
  gp : bootGP t.regs
  status : Report.Word t.mem earlyPA 4 2
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem flag {s t : State} (rel : simulation.holds s t) (h : inspect s = some ()) :
    t.regs.get 2 = Rust.stackVA ∧ t.regs.get 10 = Copy.infoDst ∧ Report.Word t.mem earlyPA 4 2 := by
  unfold inspect at h
  split at h
  case h_2 => contradiction
  rename_i a rest eq
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨sp,out⟩,base⟩,len⟩,value⟩ := ok
  refine ⟨by rw [← rel.1]; exact sp,by rw [← rel.1]; exact out,?_⟩
  have has : hasSpan t.mem a :=
    M0.Runtime.Geometry.Normalize.output rel.2 (by rw [eq]; exact List.mem_cons_self)
  have hit : a.covers earlyPA 4 = true := by
    simp only [Span.covers,base,len]
    decide +kernel
  rw [View.field rel.2.2.1 has hit]
  simpa only [Span.read,Span.offset,base,Nat.sub_self] using value

theorem run {b : BootConfig} {m : Memory} {s : State} (p : Plan b allowHigh) (sep : View.separated s.mem)
    {rs : List M0.Regions.Normalize.Region} (h : Info.Result rs m s) (src : Source s.mem) :
    ∃ t, program.run b.ram Copy.infoRet s 2 = some (Publish.caller,t) ∧ Done s.mem t := by
  obtain ⟨x,hx⟩ := View.take (base := savePA) src.space
  obtain ⟨y,hy⟩ := View.take (base := Publish.outerPA) src.outer
  have test := computed s.regs x y
  rw [init,set_known _ _ _ h.stack,set_known _ _ _ h.info,set_known _ _ _ h.flag,
    save,M0.Regions.Dram.unchanged _ (Return.field sep hx src.info),M0.Regions.Dram.unchanged _ (Return.field sep hx src.link),
    outer,M0.Regions.Dram.unchanged _ (Return.field sep hy src.caller),Early.observe] at test
  split at test
  case h_2 => contradiction
  rename_i pc u exec
  split at test
  case isFalse => contradiction
  rename_i value
  obtain rfl := (checkWord_eq _ _).mp value
  have eq : (work x y).map area = footprint := rfl
  have sub : Submem (work x y) s.mem := by
    intro u hu
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact Metadata.extract src.status
    · exact hx
    exact hy
  have ss : View.separated (work x y) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (work x y) := by unfold View.backed; rw [eq]; decide +kernel
  have route := Replay.Program.of_sites flat (View.sites_bank (Return.backing p.image bk) exec)
  obtain ⟨t,ht,q,fr,_⟩ := View.run (s := ⟨s.regs,work x y⟩) (t := s) ⟨rfl,relate ss sep sub⟩ route
  obtain ⟨stack,info,status⟩ := flag q test
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans h.gp
  refine ⟨t,ht,stack,info,by rw [← q.1]; exact gp,status,runShape ht,?_⟩
  intro a n v old free
  apply fr _ old
  change View.outside (work x y) a n
  unfold View.outside
  rw [eq]
  exact free

end M0.Runtime.Geometry.Release
