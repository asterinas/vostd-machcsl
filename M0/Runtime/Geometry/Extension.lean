import M0.Runtime.Geometry.Release
import M0.Runtime.Init.KernelInit.Frames

/-! From riscv_boot through start_kernel and ostd::init into CPU
extension initialization. The right stack boundary is the end of
the saved caller area, immediately before the still-live DTB slot. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Extension
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt
open M0.Runtime.View M0.Runtime.Allocation
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def sites : List Site :=
  rv_sites% KA.initSnapshot [(rv_pc% KA.riscv_boot [123]),(rv_pc% KA.riscv_boot [125]),
    KA.startKernel,(rv_pc% KA.startKernel [4]),KA.ostdInit,(rv_pc% KA.ostdInit [6])]

theorem flat : program.flatten [Publish.caller,KA.startKernel,KA.ostdInit] = some sites := by kernel_rfl

def low := KA.stackTop - 0xb0
def work (x y : Bytes) : Memory := [⟨low,32,x⟩,⟨Publish.outerPA,16,y⟩]
def footprint := (work (fun _ => 0) (fun _ => 0)).map area
def Stable (a : PAddr) (n : Nat) := ∀ q ∈ footprint, q.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

def inspect (s : State) : Option Unit :=
  match s.mem with
  | [a,b] =>
    if checkWord (s.regs.get 2) KernelInit.linked.second && checkWord (s.regs.get 1) (rv_pc% KA.ostdInit [6]) &&
      checkWord a.base low && a.len == 32 && checkWord (read a.bytes 24 8) (rv_pc% KA.startKernel [4]) &&
      checkWord b.base Publish.outerPA && b.len == 16 &&
      checkWord (read b.bytes 8 8) (rv_pc% KA.riscv_boot [125]) then some () else none
  | _ => none

private theorem computed (r : RegMap) (x y : Bytes) :
    Early.observe Publish.caller ⟨r.set 2 Rust.stackVA,work x y⟩ sites KA.extensionInit inspect =
      some () := by kernel_rfl

structure Done (m : Memory) (t : State) : Prop where
  stack : t.regs.get 2 = KernelInit.linked.second
  link : t.regs.get 1 = (rv_pc% KA.ostdInit [6])
  gp : bootGP t.regs
  info : t.regs.get 10 = Copy.infoDst
  caller : Report.Word t.mem (low+24) 8 (rv_pc% KA.startKernel [4])
  outer : Report.Word t.mem (Publish.outerPA+8) 8 (rv_pc% KA.riscv_boot [125])
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem slot {m : Memory} {s : Span} {a : PAddr} {n j : Nat} {v : PAddr}
    (sep : View.separated m) (has : hasSpan m s) (base : s.base = a) (len : s.len = n)
    (word : read s.bytes j 8 = v)
    (bound : a.toNat + n < 2^64 := by decide +kernel) (offset : j+8 ≤ n := by decide +kernel) :
    Report.Word m (a + BitVec.ofNat 64 j) 8 v := by
  have eq : (a+BitVec.ofNat 64 j).toNat = a.toNat+j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have hit : s.covers (a+BitVec.ofNat 64 j) 8 = true := by
    apply inside_iff.mp
    simp only [Interval.inside,area,base,len]
    omega
  rw [View.field sep has hit]
  simpa only [Span.read,Span.offset,base,eq,Nat.add_sub_cancel_left] using word

private theorem output {s t : State} (rel : simulation.holds s t) (h : inspect s = some ()) :
    t.regs.get 2 = KernelInit.linked.second ∧ t.regs.get 1 = (rv_pc% KA.ostdInit [6]) ∧
    Report.Word t.mem (low+24) 8 (rv_pc% KA.startKernel [4]) ∧
    Report.Word t.mem (Publish.outerPA+8) 8 (rv_pc% KA.riscv_boot [125]) := by
  unfold inspect at h
  split at h
  case h_2 => contradiction
  rename_i a b eq
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨sp,link⟩,xa⟩,na⟩,va⟩,xb⟩,nb⟩,vb⟩ := ok
  have ha : hasSpan t.mem a :=
    M0.Runtime.Geometry.Normalize.output rel.2 (by rw [eq]; exact List.mem_cons_self)
  have hb : hasSpan t.mem b :=
    M0.Runtime.Geometry.Normalize.output rel.2 (by rw [eq]; simp)
  exact ⟨by rw [← rel.1]; exact sp,by rw [← rel.1]; exact link,
    slot rel.2.2.1 ha xa na va,slot rel.2.2.1 hb xb nb vb⟩

theorem run {b : BootConfig} {m : Memory} {s : State} (p : Plan b allowHigh) (sep : View.separated s.mem)
    (h : Release.Done m s) (left : View.available s.mem ⟨savePA.toNat,72⟩)
    (right : View.available s.mem ⟨Publish.outerPA.toNat,16⟩) :
    ∃ t, program.run b.ram Publish.caller s 3 = some (KA.extensionInit,t) ∧ Done s.mem t := by
  obtain ⟨x,hx⟩ := View.take (base := low) (n := 32)
    (Buffers.inside left (by unfold Interval.inside; decide +kernel))
  obtain ⟨y,hy⟩ := View.take (base := Publish.outerPA) right
  have test := computed s.regs x y
  rw [set_known _ _ _ h.stack,Early.observe] at test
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
    rcases hu with rfl|rfl
    · exact hx
    exact hy
  have ss : View.separated (work x y) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (work x y) := by unfold View.backed; rw [eq]; decide +kernel
  have route := Replay.Program.of_sites flat (View.sites_bank (Return.backing p.image bk) exec)
  obtain ⟨t,ht,q,fr,_⟩ := View.run (s := ⟨s.regs,work x y⟩) (t := s) ⟨rfl,relate ss sep sub⟩ route
  obtain ⟨stack,link,caller,outer⟩ := output q test
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans h.gp
  have info : u.regs.get 10 = Copy.infoDst :=
    (Early.run_preserves (k := 10) (by decide +kernel) exec).trans h.info
  refine ⟨t,ht,stack,link,by rw [← q.1]; exact gp,by rw [← q.1]; exact info,caller,outer,
    runShape ht,?_⟩
  intro a n v old free
  apply fr _ old
  change View.outside (work x y) a n
  unfold View.outside
  rw [eq]
  exact free

end M0.Runtime.Geometry.Extension
