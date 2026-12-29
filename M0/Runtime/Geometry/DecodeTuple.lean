import M0.Code.Advance
import M0.Runtime.Geometry.DecodeWidth

/-! Dispatch to the address and size readers independently. Both
fields are taken from one in-memory FDT and the second read starts
exactly where the first one finished. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.Geometry.BigEndian M0.Runtime.Allocation M0.Runtime.View
open M0.Runtime.Geometry.Conditions
open Fdt (Widths Cells)

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

variable {b : BootConfig} {r q : RegMap} {m t : Memory} {ptr : PAddr}

theorem byteSpan {a : PAddr} {n : Nat} {xs : Bytes}
    (sep : View.separated m) (shape : t.map area = m.map area)
    (has : View.hasSpan m ⟨a,n,xs⟩) (top : a.toNat+n ≤ 2^64)
    (keep : ∀ {p v}, Report.Word m p 1 v → a.toNat ≤ p.toNat → p.toNat < a.toNat+n →
      Report.Word t p 1 v) : View.hasSpan t ⟨a,n,xs⟩ := by
  have space : View.available t ⟨a.toNat,n⟩ := by
    obtain ⟨d,hd,sub⟩ := has
    unfold View.available
    rw [shape]
    exact ⟨_,List.mem_map_of_mem hd,sub.1⟩
  have st : View.separated t := by unfold View.separated; rw [shape]; exact sep
  obtain ⟨ys,d,mem,sub,eq⟩ := View.take (base := a) space
  have dest : View.hasSpan t ⟨a,n,ys⟩ := ⟨d,mem,sub,eq⟩
  refine ⟨d,mem,sub,?_⟩
  intro j hj
  change j < n at hj
  refine Eq.trans ?_ (eq j hj)
  change xs j = ys j
  let p := BitVec.ofNat 64 (a.toNat+j)
  have addr : p.toNat = a.toNat+j := by simp [p]; omega
  have hit (u : Bytes) : (Span.mk a n u).covers p 1 = true := by
    simp only [Span.covers,addr,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have old : Report.Word m p 1 (xs j) := by
    rw [View.field sep has (hit _)]
    simp [Span.read,Span.offset,addr,Early.read]
  have new := (View.field st dest (hit _)).mp (keep old (by omega) (by omega))
  simpa [Span.read,Span.offset,addr,Early.read] using new.symm

theorem saved (h : snapshot q = snapshot r) (k : Reg) (hk : k ∈ preserved := by decide +kernel) :
    q.get k = r.get k := by
  simp only [snapshot,List.map_inj_left] at h
  exact h k hk

def sizePA := pos+24
def config : List (Reg × Addr) :=
  [(2,frameSP),(10,1),(22,frameSP+0x3020),(25,2),(26,1)]
def init (w : Widths) : List (Reg × Addr) := [(1,Field.size.returnPC w.size),(10,cursor)]

def addrSites : Cells → List Site
  | .one => rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [85]),(rv_pc% KA.parse_memory_regions [91])]
  | .two => rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [97]),(rv_pc% KA.parse_memory_regions [102])]

def sizeSites : Cells → List Site
  | .one => (rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [102]),(rv_pc% KA.parse_memory_regions [103])]) ++
      (rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [113]),(rv_pc% KA.parse_memory_regions [118])])
  | .two => rv_sites% KA.snapshot [(rv_pc% KA.parse_memory_regions [102]),(rv_pc% KA.parse_memory_regions [109])]

def sites (w : Widths) := addrSites w.address ++ sizeSites w.size
def localMem (w : Widths) := [Metadata.slot sizePA 8 (BitVec.ofNat 64 w.size.count)]
def path (w : Widths) : List Addr :=
  (match w.address with
   | .one => [(rv_next% entry [85]),(rv_next% entry [87])]
   | .two => [(rv_next% entry [97]),(rv_next% entry [99])]) ++
  (match w.size with
   | .one => [(rv_next% entry [102]),(rv_next% entry [113])]
   | .two => [(rv_next% entry [102]),(rv_next% entry [103]),(rv_next% entry [104])])

private theorem flat (w : Widths) : program.flatten (path w) = some (sites w) := by
  rcases w with ⟨(_|_),(_|_)⟩ <;> kernel_rfl

def check (w : Widths) (r : RegMap) (s : State) : Prop :=
  if Reserved.known s.regs (init w) then s.regs.get 19 = clean w.address (r.get 11) else False

def converted : Cells → Addr → Addr
  | .one => fun x => withWord (withWord x (· <<< 32)) (· >>> 32)
  | .two => applyWord (· + ·) 0

theorem converted_eq (c : Cells) (x : Addr) : converted c x = clean c x := by
  cases c <;> simp [converted,clean,zero32,withWord_eq,applyWord_eq]

abbrev addrReturn (w : Widths) := (Field.address w.size).returnPC w.address

private theorem computed (w : Widths) (r : RegMap) :
    obligations (fun _ => false) (reader w.size) (check w (Reserved.update r config))
      (addrReturn w) ⟨Reserved.update r config,localMem w⟩ (sites w) =
      (converted w.address (r.get 11) = clean w.address (r.get 11)) := by
  rcases w with ⟨(_|_),(_|_)⟩ <;> kernel_rfl

structure Saved (r : RegMap) : Prop where
  sp : r.get 2 = frameSP
  iter : r.get 22 = frameSP+0x3020
  two : r.get 25 = 2
  one : r.get 26 = 1

private theorem between (w : Widths) (p : Plan b allowHigh) (sep : View.separated m) (h : Saved r) (ok : r.get 10 = 1)
    (size : Report.Word m sizePA 8 (BitVec.ofNat 64 w.size.count)) :
    ∃ q, program.run b.ram (addrReturn w) ⟨r,m⟩ (path w).length = some (reader w.size,⟨q,m⟩) ∧
      q.get 1 = Field.size.returnPC w.size ∧ q.get 10 = cursor ∧ snapshot q = snapshot (r.set 19 (clean w.address (r.get 11))) := by
  have hr : Reserved.known r config = true := by
    simp only [Reserved.known,config,List.all_cons,List.all_nil,Bool.and_eq_true,
      checkWord_eq,bne_iff_ne,h.sp,h.iter,h.two,h.one,ok,and_true]
    decide +kernel
  have test := computed w r
  rw [Reserved.update_eq _ _ hr,converted_eq] at test
  obtain ⟨u,exec,good⟩ := Conditions.sound (Eq.mpr test rfl)
  have sub : Submem (localMem w) m := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact Metadata.extract size
  have ss : View.separated (localMem w) := by rcases w with ⟨(_|_),(_|_)⟩ <;> decide +kernel
  have bk : View.backed imageBank (localMem w) := by unfold View.backed; rcases w with ⟨(_|_),(_|_)⟩ <;> decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have rel : simulation.holds ⟨r,(localMem w)⟩ ⟨r,m⟩ := ⟨rfl,relate ss sep sub⟩
  obtain ⟨⟨q,v⟩,large,eq,_⟩ := simulation.block b.ram (addrReturn w) (sites w) rel lifted
  have same : v = m := Return.readOnly (by rcases w with ⟨(_|_),(_|_)⟩ <;> decide +kernel) large
  subst v
  unfold check at good
  split at good
  case isFalse => contradiction
  rename_i ready
  simp only [Reserved.known,init,List.all_cons,List.all_nil,Bool.and_eq_true,
    checkWord_eq,bne_iff_ne,and_true] at ready
  change u.regs = q at eq
  subst q
  refine ⟨_,Replay.Program.of_sites (flat w) large,ready.1.2,ready.2.2,?_⟩
  apply List.map_congr_left
  intro k hk
  by_cases e : k = 19
  · subst k; exact good
  have test : keepsRegs (preserved.erase 19) (sites w) = true := by rcases w with ⟨(_|_),(_|_)⟩ <;> decide +kernel
  have kept := Early.run_preserves (List.all_eq_true.mp test k ((List.mem_erase_of_ne e).mpr hk)) exec
  simp only [RegMap.get,RegMap.set,e,ite_false] at kept ⊢
  exact kept

structure Source (w : Widths) (b : BootConfig) (dt : File) (j : Nat) (s : State) : Prop where
  sep : View.separated s.mem
  length : dt.size = b.dtbBytes
  mapped : b.dtb.toNat + dt.size ≤ 2^39
  file : View.hasSpan s.mem (blob b.dtb dt)
  valid : j+w.length ≤ dt.size
  regs : Saved s.regs
  arg : s.regs.get 10 = cursor
  link : s.regs.get 1 = addrReturn w
  pair : Cursor s.mem (Rust.linearVA b.dtb + BitVec.ofNat 64 j) ((Field.address w.size).total w.address)
  size : Report.Word s.mem sizePA 8 (BitVec.ofNat 64 w.size.count)

structure Tuple (w : Widths) (dt : File) (j : Nat) (s t : State) : Prop where
  some : t.regs.get 10 = 1
  base : (t.regs.get 19).toNat = Fdt.be dt j w.address.bytes
  size : (clean w.size (t.regs.get 11)).toNat = Fdt.be dt (j+w.address.bytes) w.size.bytes
  empty : Report.Word t.mem remPA 8 0
  keep : ∀ k ∈ preserved, k ≠ 19 → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem pos 16

def blocks (w : Widths) := 2 + ((path w).length + 2)

theorem tuple {w : Widths} {dt : File} {j : Nat} {s : State} (p : Plan b allowHigh) (h : Source w b dt j s) :
    ∃ t, program.run b.ram (reader w.address) s (blocks w) = some (Field.size.returnPC w.size,t) ∧ Tuple w dt j s t := by
  have hr : b.ram.contains b.dtb dt.size := h.length.symm ▸ p.valid.reserved.2.2
  have valid := h.valid
  unfold Widths.length at valid
  obtain ⟨u,address,d⟩ := readField p w.address (.address w.size) j h.arg h.link h.pair hr
    h.mapped h.sep h.file (by omega)
  have shape := runShape address
  have sep : View.separated u.mem := by unfold View.separated; rw [shape]; exact h.sep
  have file : View.hasSpan u.mem (blob b.dtb dt) := by
    have top := h.mapped
    apply byteSpan h.sep shape h.file (by omega)
    intro a v old lo _
    apply d.writes.keep old
    have left : pos.toNat + 16 ≤ 0x80290000 := by decide +kernel
    have right : 0x80290000 < b.dtbStart := p.layout.gap
    rw [p.valid.dtb_toNat] at lo
    unfold apart
    omega
  have regs : Saved u.regs := ⟨(saved d.saved 2).trans h.regs.sp,(saved d.saved 22).trans h.regs.iter,
    (saved d.saved 25).trans h.regs.two,(saved d.saved 26).trans h.regs.one⟩
  obtain ⟨q,mid,link,arg,snapshot'⟩ :=
    between w p sep regs d.some (d.writes.keep h.size (by decide +kernel))
  have pair := d.updated
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at pair
  have rest : (Field.address w.size).rest = Field.size.total w.size := by
    exact (BitVec.add_zero (BitVec.ofNat 64 w.size.bytes)).symm
  rw [rest] at pair
  obtain ⟨t,length,done⟩ := readField p w.size .size (j+w.address.bytes) arg link pair
    hr h.mapped sep file (by omega)
  have eq := done.saved.trans snapshot'
  have nineteen : t.regs.get 19 = clean w.address (u.regs.get 11) := saved eq 19
  refine ⟨t,transfer address (transfer mid length),done.some,?_,done.result,done.updated.len,?_,
    d.writes.trans done.writes⟩
  · rw [nineteen]; exact d.result
  intro k hk ne
  rw [saved eq k hk]
  have old := saved d.saved k hk
  simp only [RegMap.get,RegMap.set,ne,ite_false] at old ⊢
  exact old

end M0.Runtime.Geometry.Decode
