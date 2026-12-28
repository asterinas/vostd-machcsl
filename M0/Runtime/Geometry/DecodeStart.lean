import M0.Runtime.Geometry.DecodeTuple
import M0.Runtime.Geometry.DecodeStore

/-! The output of nodeReg is a slice and two cell counts. The parser
copies these four words to its local iterator before dispatching the
first u64 read. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.DecodeStart
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Runtime.Geometry.Conditions
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def pc := entry+0xb8
def sites := replay Dram.Sites.all [0,1,2]
def initial : List (Reg × Addr) := [(2,frameSP),(9,Collect.output),(18,KA.deviceTree),
  (20,destination+0x3000),(21,KA.deviceTree-0x20),(22,frameSP+0x3020),(24,destination),(25,2)]
def final : List (Reg × Addr) := [(1,Decode.Field.address.link),(10,Decode.cursor),(8,8),
  (23,0),(26,1),(27,512)] ++ initial
def src := phys (frameSP+0x3020)
def work (xs : Bytes) (ptr : PAddr) : Memory :=
  [⟨Decode.pos,32,xs⟩,Metadata.slot src 8 ptr,Metadata.slot (src+8) 8 16,
   Metadata.slot (src+16) 8 2,Metadata.slot (src+24) 8 2]
def footprint := (work (fun _ => 0) 0).map area
def region : Interval := ⟨Decode.pos.toNat,32⟩
def Stable (a : PAddr) (n : Nat) := region.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

private theorem flat : program.flatten [pc,entry+0xe2,entry+0x110] = some sites := by kernel_rfl

def check (ptr : PAddr) (s : State) : Prop :=
  if Reserved.known s.regs final then
    match s.mem with
    | d :: _ =>
      if checkWord d.base Decode.pos && d.len == 32 && checkWord (read d.bytes 8 8) 16 &&
        checkWord (read d.bytes 16 8) 2 && checkWord (read d.bytes 24 8) 2 then
        read d.bytes 0 8 = ptr
      else False
    | _ => False
  else False

def fetch (v : PAddr) := Load.extend .ld
  ((Metadata.slot src 8 v).read (physical (frameSP+0x3020+0)) 8)

private theorem stores (r : RegMap) (xs : Bytes) (ptr : PAddr) :
    Scope.checked region ⟨Reserved.update r initial,work xs ptr⟩ sites = true := by kernel_rfl

private theorem computed (r : RegMap) (xs : Bytes) (ptr : PAddr) :
    obligations (fun _ => false) KA.fdtU64 (check ptr) pc ⟨Reserved.update r initial,work xs ptr⟩ sites =
      (pack (fetch ptr) = ptr) := by kernel_rfl

private theorem fetch_eq (v : PAddr) : fetch v = v := by
  have off : (Metadata.slot src 8 v).offset (physical (frameSP+0x3020+0)) = 0 := by
    change (Metadata.slot src 8 0).offset (physical (frameSP+0x3020+0)) = 0
    decide +kernel
  rw [fetch,Span.read,off]
  exact pack_eq v

structure Iterator (m : Memory) (ptr : PAddr) : Prop where
  address : Report.Word m src 8 ptr
  size : Report.Word m (src+8) 8 16
  ac : Report.Word m (src+16) 8 2
  sc : Report.Word m (src+24) 8 2

structure Done (m : Memory) (ptr : PAddr) (t : State) : Prop where
  regs : Reserved.known t.regs final = true
  gp : bootGP t.regs
  pair : Decode.Cursor t.mem ptr 16
  addr : Report.Word t.mem DecodeStore.addrPA 8 2
  size : Report.Word t.mem Decode.sizePA 8 2
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

theorem run {b : BootConfig} {s : State} {ptr : PAddr} (p : Plan b allowHigh)
    (sep : View.separated s.mem) (space : View.available s.mem Buffers.deep)
    (regs : Reserved.known s.regs initial = true) (gp : bootGP s.regs)
    (it : Iterator s.mem ptr) :
    ∃ t, program.run b.ram pc s 3 = some (KA.fdtU64,t) ∧ Done s.mem ptr t := by
  obtain ⟨xs,hd⟩ := View.take (base := Decode.pos) (n := 32)
    (Buffers.inside space (by unfold Interval.inside; decide +kernel))
  have test := computed s.regs xs ptr
  rw [Reserved.update_eq _ _ regs,fetch_eq,pack_eq] at test
  obtain ⟨u,exec,complete⟩ := Conditions.sound (Eq.mpr test rfl)
  have eq : (work xs ptr).map area = footprint := rfl
  have sub : Submem (work xs ptr) s.mem := by
    intro v hv
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · exact hd
    · exact Metadata.extract it.address
    · exact Metadata.extract it.size
    · exact Metadata.extract it.ac
    exact Metadata.extract it.sc
  have ss : View.separated (work xs ptr) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (work xs ptr) := by unfold View.backed; rw [eq]; decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have rel : simulation.holds ⟨s.regs,work xs ptr⟩ s := ⟨rfl,relate ss sep sub⟩
  obtain ⟨t,large,q⟩ := simulation.block b.ram pc sites rel lifted
  have ht := Replay.Program.of_sites flat large
  have hg : bootGP u.regs := (Early.run_preserves (k := 3) (by decide +kernel) exec).trans gp
  unfold check at complete
  split at complete
  case isFalse => contradiction
  rename_i ready
  split at complete
  case h_2 => contradiction
  rename_i d rest mem
  split at complete
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨base,len⟩,sz⟩,ac⟩,sc⟩ := ok
  have has : hasSpan t.mem d := M0.Runtime.Geometry.Normalize.output q.2
    (by rw [mem]; exact List.mem_cons_self)
  have field {a : PAddr} {j : Nat} {v : PAddr} (r : read d.bytes j 8 = v)
      (off : a.toNat = Decode.pos.toNat+j) (limit : j+8 ≤ 32) : Report.Word t.mem a 8 v := by
    have hit : d.covers a 8 = true := by
      simp only [Span.covers,base,len,off,Bool.and_eq_true,decide_eq_true_eq]
      omega
    rw [View.field q.2.2.1 has hit]
    simpa only [Span.read,Span.offset,base,off,Nat.add_sub_cancel_left] using r
  refine ⟨t,ht,by rw [← q.1]; exact ready,by rw [← q.1]; exact hg,
    ⟨field complete (by decide +kernel) (by decide),field sz (by decide +kernel) (by decide)⟩,
    field ac (by decide +kernel) (by decide),field sc (by decide +kernel) (by decide),runShape ht,?_⟩
  intro a n v old free
  have check := stores s.regs xs ptr
  rw [Reserved.update_eq _ _ regs] at check
  exact Scope.keep check rel exec large (Return.backing p.image bk) old free

end M0.Runtime.Geometry.DecodeStart
