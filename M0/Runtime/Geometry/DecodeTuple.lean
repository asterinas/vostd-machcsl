import M0.Runtime.Geometry.DecodeCall

/-! Run the read of a 2-cell address, the intervening branch on
#size-cells and the read of a 2-cell length. There is no fixed file
offset or baked-in address/size. Both u64 calls read a single DTB
already in machine memory. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.Geometry.BigEndian M0.Runtime.Allocation M0.Runtime.View
open M0.Runtime.Geometry.Conditions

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
def init : List (Reg × Addr) := [(1,Field.size.link),(10,cursor)]
def sites : List Site := rv_sites% KA.snapshot [KA.parse_memory_regions+0x120,KA.parse_memory_regions+0x144]
def localMem := [Metadata.slot sizePA 8 2]

private theorem flat : program.flatten [entry+0x120,entry+0x124,entry+0x12c,entry+0x130,entry+0x134] =
    some sites := by kernel_rfl

def check (r : RegMap) (s : State) : Prop :=
  if Reserved.known s.regs init then s.regs.get 19 = r.get 11 else False

private theorem computed (r : RegMap) :
    obligations (fun _ => false) KA.fdtU64 (check (Reserved.update r config))
      Field.address.link ⟨Reserved.update r config,localMem⟩ sites =
      (applyWord (· + ·) 0#64 (r.get 11) = r.get 11) := by kernel_rfl

structure Saved (r : RegMap) : Prop where
  sp : r.get 2 = frameSP
  iter : r.get 22 = frameSP+0x3020
  two : r.get 25 = 2
  one : r.get 26 = 1

private theorem between (p : Plan b allowHigh) (sep : View.separated m) (h : Saved r) (ok : r.get 10 = 1)
    (size : Report.Word m sizePA 8 2) :
    ∃ q, program.run b.ram Field.address.link ⟨r,m⟩ 5 = some (KA.fdtU64,⟨q,m⟩) ∧
      q.get 1 = Field.size.link ∧ q.get 10 = cursor ∧ snapshot q = snapshot (r.set 19 (r.get 11)) := by
  have hr : Reserved.known r config = true := by
    simp only [Reserved.known,config,List.all_cons,List.all_nil,Bool.and_eq_true,
      checkWord_eq,bne_iff_ne,h.sp,h.iter,h.two,h.one,ok,and_true]
    decide +kernel
  have test := computed r
  rw [Reserved.update_eq _ _ hr,applyWord_eq,BitVec.zero_add] at test
  obtain ⟨u,exec,good⟩ := Conditions.sound (Eq.mpr test rfl)
  have sub : Submem localMem m := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact Metadata.extract size
  have ss : View.separated localMem := by decide +kernel
  have bk : View.backed imageBank localMem := by unfold View.backed; decide +kernel
  have lifted := View.sites_bank (Return.backing p.image bk) exec
  have rel : simulation.holds ⟨r,localMem⟩ ⟨r,m⟩ := ⟨rfl,relate ss sep sub⟩
  obtain ⟨⟨q,v⟩,large,eq,_⟩ := simulation.block b.ram Field.address.link sites rel lifted
  have same : v = m := Return.readOnly (by decide +kernel) large
  subst v
  unfold check at good
  split at good
  case isFalse => contradiction
  rename_i ready
  simp only [Reserved.known,init,List.all_cons,List.all_nil,Bool.and_eq_true,
    checkWord_eq,bne_iff_ne,and_true] at ready
  change u.regs = q at eq
  subst q
  refine ⟨_,Replay.Program.of_sites flat large,ready.1.2,ready.2.2,?_⟩
  apply List.map_congr_left
  intro k hk
  by_cases e : k = 19
  · subst k; exact good
  have test : keepsRegs (preserved.erase 19) sites = true := by decide +kernel
  have kept := Early.run_preserves (List.all_eq_true.mp test k ((List.mem_erase_of_ne e).mpr hk)) exec
  simp only [RegMap.get,RegMap.set,e,ite_false] at kept ⊢
  exact kept

structure Source (b : BootConfig) (dt : File) (j : Nat) (s : State) : Prop where
  sep : View.separated s.mem
  length : dt.size = b.dtbBytes
  mapped : b.dtb.toNat + dt.size ≤ 2^39
  file : View.hasSpan s.mem (blob b.dtb dt)
  valid : j+16 ≤ dt.size
  regs : Saved s.regs
  arg : s.regs.get 10 = cursor
  link : s.regs.get 1 = Field.address.link
  pair : Cursor s.mem (Rust.linearVA b.dtb + BitVec.ofNat 64 j) 16
  size : Report.Word s.mem sizePA 8 2

structure Tuple (dt : File) (j : Nat) (s t : State) : Prop where
  some : t.regs.get 10 = 1
  base : (t.regs.get 19).toNat = Fdt.be dt j 8
  size : (t.regs.get 11).toNat = Fdt.be dt (j+8) 8
  empty : Report.Word t.mem remPA 8 0
  keep : ∀ k ∈ preserved, k ≠ 19 → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem pos 16

theorem tuple {dt : File} {j : Nat} {s : State} (p : Plan b allowHigh) (h : Source b dt j s) :
    ∃ t, program.run b.ram KA.fdtU64 s 9 = some (Field.size.link,t) ∧ Tuple dt j s t := by
  have hr : b.ram.contains b.dtb dt.size := h.length.symm ▸ p.valid.reserved.2.2
  have valid := h.valid
  have first := octetsFile hr h.mapped h.sep h.file j (by omega)
  obtain ⟨u,address,d⟩ := run p .address h.arg h.link h.pair first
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
    between p sep regs d.some (d.writes.keep h.size (by decide +kernel))
  have second := octetsFile hr h.mapped sep file (j+8) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at second
  obtain ⟨t,length,done⟩ := run p .size arg link d.updated second
  have eq := done.saved.trans snapshot'
  have nineteen : t.regs.get 19 = u.regs.get 11 := saved eq 19
  refine ⟨t,transfer address (transfer mid length),done.some,?_,?_,done.updated.len,?_,
    d.writes.trans done.writes⟩
  · rw [nineteen,d.result,Eight.file]
  · rw [done.result,Eight.file]
  intro k hk ne
  rw [saved eq k hk]
  have old := saved d.saved k hk
  simp only [RegMap.get,RegMap.set,ne,ite_false] at old ⊢
  exact old

end M0.Runtime.Geometry.Decode
