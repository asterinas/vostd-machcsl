import M0.Code.Advance
import M0.Runtime.Geometry.DecodeTuple
import M0.Memory.Regions.DramSites

/-! The non-empty RAM branch appends the first record. Re-entering
the iterator after the two field reads takes the empty branch. The return
address and arguments are ready for the reservations query. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.DecodeStore
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Rust.PostFdt M0.Runtime.Geometry.Conditions
open private M0.Runtime.Geometry.Normalize.output from M0.Runtime.Geometry.MergeRoute

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

open Fdt (Cells Widths)

def pc (w : Widths) := Decode.Field.size.returnPC w.size

def dispatch : Cells → List Site
  | .one => Dram.Sites.parse_memory_regions_at77 ++ rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [79]),(rv_pc% KA.parse_memory_regions [85])]
  | .two => Dram.Sites.parse_memory_regions_at77 ++ Dram.Sites.parse_memory_regions_at92

def dispatchPath : Cells → List Addr
  | .one => [(rv_next% entry [77]),(rv_next% entry [79]),(rv_next% entry [80])]
  | .two => [(rv_next% entry [77]),(rv_next% entry [92])]

def endReader : Cells → List Site
  | .one => (rv_sites% Blocks.extraSnapshot [Decode.Narrow.base,(rv_pc% Blocks.fdtU32 [3])]) ++
      (rv_sites% Blocks.extraSnapshot [(rv_pc% Blocks.fdtU32 [21]),(rv_pc% Blocks.fdtU32 [23])]) ++
      (rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [85]),(rv_pc% KA.parse_memory_regions [87])])
  | .two => Dram.Sites.fdtU64_at0 ++ Dram.Sites.fdtU64_at57 ++
      Dram.Sites.parse_memory_regions_at97

def checkSize : Cells → List Site
  | .one => rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [118]),(rv_pc% KA.parse_memory_regions [123])]
  | .two => Dram.Sites.parse_memory_regions_at109 ++ Dram.Sites.parse_memory_regions_at111 ++
      Dram.Sites.parse_memory_regions_at112

def sites (w : Widths) := checkSize w.size ++
  Dram.Sites.parse_memory_regions_at123 ++ Dram.Sites.parse_memory_regions_at124 ++
  dispatch w.address ++ endReader w.address ++ Dram.Sites.parse_memory_regions_at135

def path (w : Widths) : List Addr :=
  (match w.size with
    | .one => [pc w,(rv_next% entry [120])]
    | .two => [pc w,(rv_next% entry [111]),(rv_next% entry [112])]) ++
  [(rv_next% entry [123]),(rv_next% entry [124])] ++ dispatchPath w.address ++
  (match w.address with
    | .one => [Decode.Narrow.base,(rv_pc% Blocks.fdtU32 [21]),(rv_next% entry [85])]
    | .two => [KA.fdtU64,(rv_pc% KA.fdtU64 [57]),(rv_next% entry [97])]) ++ [(rv_next% entry [135])]

def initial : List (Reg × Addr) := [(2,frameSP),(8,8),(9,Collect.output),(10,1),
  (18,KA.deviceTree),(20,destination+0x3000),(21,fdtAnchor),
  (22,frameSP+0x3020),(23,0),(24,destination),(25,2),(26,1),(27,512)]
def final : List (Reg × Addr) := [(1,(rv_next% entry [141])),(10,frameSP+0x3040),(11,KA.deviceTree),
  (18,KA.deviceTree),(24,destination),(25,2)] ++ CollectStart.initial
def addrPA := Decode.pos+16

def work (w : Widths) (ds : Bytes) : Memory :=
  [Geometry.Normalize.input ds,Metadata.slot Search.gapPA 8 0,Metadata.slot addrPA 8 (BitVec.ofNat 64 w.address.count),
   Metadata.slot Decode.remPA 8 0]
def footprint := (work .wide (fun _ => 0)).map area
def Stable (a : PAddr) (n : Nat) := ∀ d ∈ footprint, d.apart ⟨a.toNat,n⟩
instance (a : PAddr) (n : Nat) : Decidable (Stable a n) := by unfold Stable; infer_instance

private theorem flat (w : Widths) :
    program.flatten (path w) = some (sites w) := by
  rcases w with ⟨(_|_),(_|_)⟩ <;> kernel_rfl

def complete (xs : Bytes) (s : State) : Prop :=
  if Reserved.known s.regs final then
    match s.mem with
    | d :: g :: _ =>
      if checkWord g.base Search.gapPA && g.len == 8 && checkWord (read g.bytes 0 8) 1 then
        d = Geometry.Normalize.input xs
      else False
    | _ => False
  else False

def insert (ds : Bytes) (a n : Addr) := (Region.mk a n 8).put ds 0
def rawSet (ds : Bytes) (a n : Addr) :=
  let d := Geometry.Normalize.input ds
  let d := d.set (physical (destination+0)) 8 (some a)
  let d := d.set (physical (destination+8)) 8 (some n)
  d.set (physical (destination+16)) 1 (some 8)

def sizeReg : Cells → Addr → Addr
  | .one => fun x => withWord (withWord x (· <<< 32)) (· >>> 32)
  | .two => id

private theorem clean (c : Cells) (x : Addr) : sizeReg c x = Decode.clean c x := by
  cases c <;> simp [sizeReg,Decode.clean,Decode.zero32,withWord_eq]

def branch (w : Widths) := if w.size == .one then (rv_next% entry [122]) else (rv_next% entry [111])

private theorem computed (w : Widths) (r : RegMap) (ds : Bytes) :
    let n := sizeReg w.size (r.get 11)
    obligations (fun p => p == branch w) KA.reservations (complete (insert ds (r.get 19) n))
      (pc w) ⟨Reserved.update r initial,work w ds⟩ (sites w) =
      (bcond .BEQ n 0 = false ∧
       rawSet ds (r.get 19) n = Geometry.Normalize.input (insert ds (r.get 19) n)) := by
  dsimp only
  rcases w with ⟨(_|_),(_|_)⟩ <;> kernel_rfl

theorem row (b : BootConfig) (ds : Bytes) :
    (ramFor b).atOffset (insert ds b.base b.bytes) 0 := by
  refine ⟨?_,?_,?_⟩
  · apply Eq.trans _ (pack_eq _); kernel_rfl
  · apply Eq.trans _ (pack_eq _); kernel_rfl
  kernel_rfl

structure Source (w : Widths) (b : BootConfig) (s : State) : Prop where
  sep : View.separated s.mem
  regs : Reserved.known s.regs initial = true
  base : s.regs.get 19 = b.base
  size : Decode.clean w.size (s.regs.get 11) = b.bytes
  gp : bootGP s.regs
  space : View.available s.mem Buffers.deep
  count : Report.Word s.mem Search.gapPA 8 0
  addr : Report.Word s.mem addrPA 8 (BitVec.ofNat 64 w.address.count)
  empty : Report.Word s.mem Decode.remPA 8 0

structure Done (b : BootConfig) (m : Memory) (t : State) : Prop where
  regs : Reserved.known t.regs final = true
  gp : bootGP t.regs
  row : ∃ ds, hasSpan t.mem (Geometry.Normalize.input ds) ∧ (ramFor b).atOffset ds 0
  count : Report.Word t.mem Search.gapPA 8 1
  shape : t.mem.map area = m.map area
  keep : ∀ {a n v}, Report.Word m a n v → Stable a n → Report.Word t.mem a n v

private theorem rawSet_eq (ds : Bytes) (a n : Addr) :
    rawSet ds a n = Geometry.Normalize.input (insert ds a n) := by
  have off {i : Nat} (h : i ∈ [0,8,16]) (xs : Bytes) :
      (Geometry.Normalize.input xs).offset (physical (destination+BitVec.ofNat 64 i)) = i := by
    change (Geometry.Normalize.input (fun _ => 0)).offset (physical (destination+BitVec.ofNat 64 i)) = i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> subst i <;> decide +kernel
  have x := off (i := 0) (by decide)
  have y := off (i := 8) (by decide)
  have z := off (i := 16) (by decide)
  simp only [rawSet,Geometry.Normalize.input,Span.set,Span.offset] at x y z ⊢
  simp only [show (0 : Addr) = BitVec.ofNat 64 0 by rfl,
    show (8 : Addr) = BitVec.ofNat 64 8 by rfl,show (16 : Addr) = BitVec.ofNat 64 16 by rfl,
    x ds,y ds,z ds]
  rfl

private theorem inspect {s t : State} {xs : Bytes}
    (q : simulation.holds s t) (h : complete xs s) :
    Reserved.known t.regs final = true ∧ hasSpan t.mem (Geometry.Normalize.input xs) ∧
      Report.Word t.mem Search.gapPA 8 1 := by
  unfold complete at h
  split at h
  case isFalse => contradiction
  rename_i hr
  split at h
  case h_2 => contradiction
  rename_i d g rest eq
  split at h
  case isFalse => contradiction
  rename_i ok
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
  obtain ⟨⟨base,len⟩,value⟩ := ok
  have hg : hasSpan t.mem g :=
    M0.Runtime.Geometry.Normalize.output q.2 (by rw [eq]; simp)
  refine ⟨by rw [← q.1]; exact hr,
    M0.Runtime.Geometry.Normalize.output q.2 (by rw [eq,h]; exact List.mem_cons_self),?_⟩
  have hit : g.covers Search.gapPA 8 = true := by
    simp only [Span.covers,base,len]
    decide +kernel
  rw [View.field q.2.2.1 hg hit]
  simpa only [Span.read,Span.offset,base,Nat.sub_self] using value

theorem run {w : Widths} {b : BootConfig} {s : State} (p : Plan b allowHigh) (h : Source w b s) :
    ∃ t, program.run b.ram (pc w) s (path w).length = some (KA.reservations,t) ∧ Done b s.mem t := by
  obtain ⟨ds,hd⟩ := View.take (base := phys destination) (n := 0x3000)
    (Buffers.inside h.space (by unfold Interval.inside; decide +kernel))
  have nz : bcond .BEQ b.bytes 0 = false := by
    simp only [bcond,beq_eq_false_iff_ne]
    intro e
    have eq := congrArg BitVec.toNat e
    have top := p.valid.top
    have room := p.valid.room
    unfold RamBank.limit at top
    change b.ram.size % (2^64) = 0 at eq
    omega
  have test := computed w s.regs ds
  dsimp only at test
  rw [Reserved.update_eq _ _ h.regs,rawSet_eq,h.base,clean,h.size] at test
  obtain ⟨u,exec,complete⟩ := Conditions.sound (Eq.mpr test ⟨nz,rfl⟩)
  have eq : (work w ds).map area = footprint := rfl
  have sub : Submem (work w ds) s.mem := by
    intro v hv
    simp only [work,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact hd
    · exact Metadata.extract h.count
    · exact Metadata.extract h.addr
    exact Metadata.extract h.empty
  have ss : View.separated (work w ds) := by unfold View.separated; rw [eq]; decide +kernel
  have bk : View.backed imageBank (work w ds) := by unfold View.backed; rw [eq]; decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have rel : simulation.holds ⟨s.regs,work w ds⟩ s := ⟨rfl,relate ss h.sep sub⟩
  obtain ⟨t,ht,q,fr,_⟩ := View.run rel (Replay.Program.of_sites (flat w) lifted)
  have gp : bootGP u.regs := (Early.run_preserves (k := 3) (by rcases w with ⟨(_|_),(_|_)⟩ <;> decide +kernel) exec).trans h.gp
  obtain ⟨regs,rowsOut,count⟩ := inspect q complete
  refine ⟨t,ht,regs,by rw [← q.1]; exact gp,⟨_,rowsOut,row b ds⟩,count,runShape ht,?_⟩
  intro a n v old free
  exact fr free old

end M0.Runtime.Geometry.DecodeStore
