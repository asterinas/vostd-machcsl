import M0.Runtime.Allocation.Loop

/-! The first early_alloc obtains a page-rounded pointer table. The
linked memset clears the entire allocation, including padding after the
last pointer. Keep the byte-count and slot-count bounds separate. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def tableBytes (b : BootConfig) := Processors.Request.bytesFor b.harts
def tableSize (b : BootConfig) := BitVec.ofNat 64 (tableBytes b)
def wordCount (b : BootConfig) := tableBytes b / 8
def tableLink := rv_pc% KA.copyBsp [33]
def fillLink := rv_pc% KA.copyBsp [43]
def TableSpace (b : BootConfig) (m : Memory) := ∀ i < wordCount b, Has m (slot b i) 8

variable {b : BootConfig} {i : Nat}

namespace Plan
variable {allowHigh : Bool} (p : Plan b allowHigh)
include p

theorem words : 8 * wordCount b = tableBytes b ∧ b.harts - 1 ≤ wordCount b := by
  have tr := p.tableBound
  unfold wordCount tableBytes
  omega

theorem bytes_eq : (tableSize b).toNat = tableBytes b := by
  have tr := p.tableBound
  exact Nat.mod_eq_of_lt (show tableBytes b < 2^64 by unfold tableBytes; omega)

theorem minBytes (multi : 1 < b.harts) : 4096 ≤ tableBytes b := by
  have := (Processors.Request.bounds multi (Nat.le_of_lt p.count)).1
  have tr := p.tableBound
  unfold tableBytes
  omega

theorem tableEnd : (table b).toNat + tableBytes b = copiesStart b := by
  rw [p.base]
  rfl

theorem startLimit : copiesStart b ≤ metaStart b :=
  (p.copyBound (Nat.le_refl (b.harts - 1))).1

theorem cell_eq (hi : i ≤ wordCount b) : (slot b i).toNat = (table b).toNat + 8 * i := by
  have w := p.words.1
  have a := p.tableEnd
  have l := p.startLimit
  have e := p.end_le
  have t := p.top
  exact wordAt_eq (by omega)

theorem cellTop (hi : i < wordCount b) : (slot b i).toNat + 8 ≤ copiesStart b := by
  rw [p.cell_eq (Nat.le_of_lt hi), ← p.tableEnd, ← p.words.1]
  omega

end Plan

theorem ptr_zero (b : BootConfig) : ptr b 0 = direct (table b) := by
  simp [ptr, slot]

/-- Inputs available at the compiled allocator call for the table. -/
structure TableArgs (b : BootConfig) (r : RegMap) : Prop where
  link : r.get 1 = tableLink
  sp : r.get 2 = callerSP
  count : r.get 8 = BitVec.ofNat 64 (b.harts - 1)
  align : r.get 10 = 4096
  amount : r.get 11 = tableSize b
  bytes : r.get 18 = tableSize b
  page : r.get 19 = 4096
  todo : r.get 21 = left b 0

/-- Values live across the call to memset. -/
structure Live (b : BootConfig) (r : RegMap) : Prop where
  sp : r.get 2 = callerSP
  count : r.get 8 = BitVec.ofNat 64 (b.harts - 1)
  page : r.get 19 = 4096
  todo : r.get 21 = left b 0

theorem Live.keep {r t : RegMap} (h : Live b r) (k : Keeps r t) (sp : t.get 2 = r.get 2) :
    Live b t :=
  ⟨sp.trans h.sp, (k 8 (by decide)).trans h.count, (k 19 (by decide)).trans h.page,
    (k 21 (by decide)).trans h.todo⟩

theorem allocateTable {m : Memory} {r : RegMap} {arena : Pools.Arena} {upper : PAddr}
    {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (bank : arena.ram = b.ram)
    (req : Request arena (table b) (tableSize b))
    (a : TableArgs b r) (f : Fields arena m (table b) 0 upper) :
    let t := resultRegs r (tableSize b) (table b) arena
    let out := returned m tableLink (dst b 0)
    program.run b.ram KA.earlyAlloc ⟨r,m⟩ 13 = some (tableLink, ⟨t,out⟩) ∧
      Live b t ∧ t.get 3 = r.get 3 ∧ t.get 10 = 1 ∧ t.get 11 = table b ∧
      t.get 18 = tableSize b ∧ Fields arena out (dst b 0) 0 upper := by
  have img : imageBank.Within arena.ram := bank.symm ▸ p.image
  obtain ⟨run,k,fields⟩ := allocateLow img req f a.sp a.align a.amount
  have advance : table b + tableSize b = dst b 0 := p.advanceTable multi
  rw [bank, a.link, advance, show jumpPc tableLink = tableLink by decide +kernel] at run
  rw [a.link, advance] at fields
  have init : Live b r := ⟨a.sp,a.count,a.page,a.todo⟩
  exact ⟨run, init.keep k.keeps k.stack, k.gp, k.some, k.data, (k.saved 18 (by decide)).trans a.bytes,
    fields⟩

end M0.Runtime.Allocation
