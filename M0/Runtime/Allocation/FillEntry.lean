import M0.Runtime.Allocation.FillCall

/-! The complete pointer allocation is page aligned and at least one
page long. The length and alignment checks in memset therefore reach
the doubleword loop with a zero fill word. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def fillPC := fillStart + 0x48
def fillExit := fillStart + 0x50

structure FillRegs (b : BootConfig) (i : Nat) (r : RegMap) : Prop extends FillLive b r where
  len : r.get 12 = tableSize b
  stop : r.get 13 = Allocation.stop b
  target : r.get 14 = ptr b i
  zero : r.get 15 = 0

namespace FillEntry

def aligned (x : PAddr) (r : RegMap) :=
  (((r.set 13 16).set 13 (0 - direct x)).set 13 0).set 14 (direct x)

def rounded (b : BootConfig) (r : RegMap) :=
  ((r.set 12 (tableSize b)).set 13 (tableSize b)).set 13 (stop b)

def spread (r : RegMap) :=
  let s := (((r.set 15 0x10101000).set 15 0x101010000).set 16 0).set 15 0x101010100
  ((s.set 15 0).set 16 0).set 15 0

def prepared (b : BootConfig) (r : RegMap) := spread (rounded b (aligned (table b) r))

variable {b : BootConfig} {r : RegMap}

theorem length {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (h : FillArgs b r) (m : Memory) :
    program.step b.ram fillStart ⟨r,m⟩ = some (fillStart+6, ⟨r.set 13 16,m⟩) := by
  have eq : program.step b.ram fillStart ⟨r,m⟩ =
    (Act.run (fillStart+2) (fillStart+6) ⟨r.set 13 16,m⟩
      (.core (.simple (.branch .BLTU 12 13 0x5a))) b.ram).bind (suffixRun b660 2 b.ram) := by
    kernel_rfl
  have ok : bcond .BLTU ((r.set 13 16).get 12) ((r.set 13 16).get 13) = false := by
    change decide ((r.get 12).toNat < 16) = false
    rw [h.len, p.bytes_eq]
    have := p.minBytes multi
    exact decide_eq_false (by omega)
  rw [eq, branch (pc := fillStart+2) (k := 0x5a) ok]
  rfl

theorem align {allowHigh : Bool} (p : Plan b allowHigh) (h : FillArgs b r) (m : Memory) :
    program.step b.ram (fillStart+6) ⟨r.set 13 16,m⟩ =
      some (fillStart+0x22, ⟨aligned (table b) r,m⟩) := by
  have eq : program.step b.ram (fillStart+6) ⟨(r.set 10 (direct (table b))).set 13 16,m⟩ =
      some (fillStart+0x22, ⟨aligned (table b) (r.set 10 (direct (table b))),m⟩) := by
    rw [p.table_eq]
    rfl
  rw [set_known _ _ _ h.target] at eq
  exact eq

theorem prepare {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (limit : copiesStart b ≤ linearLimit)
    (h : FillArgs b r) (m : Memory) :
    program.step b.ram (fillStart+0x22) ⟨aligned (table b) r,m⟩ =
      some (fillStart+0x2e, ⟨rounded b (aligned (table b) r),m⟩) := by
  let v := aligned (table b) r
  let len := applyWord (· - ·) (r.get 12) 0#64
  let bytes := applyWord (· &&& ·) len 0xfffffffffffffff8
  let endpoint := applyWord (· + ·) bytes (direct (table b))
  have eq : program.step b.ram (fillStart+0x22) ⟨v,m⟩ =
      (Act.run (fillStart+0x2a) (fillStart+0x2e)
        ⟨((v.set 12 len).set 13 bytes).set 13 endpoint,m⟩
        (.core (.simple (.branch .BGEU 14 13 0x26))) b.ram).bind (suffixRun b662 4 b.ram) := by
    unfold endpoint bytes len v
    kernel_rfl
  have el : len = tableSize b := by unfold len; rw [applyWord_eq, BitVec.sub_zero, h.len]
  have eb : bytes = tableSize b := by unfold bytes; rw [applyWord_eq, el, Copy.highBits p.aligned]
  have ee : endpoint = stop b := by unfold endpoint; rw [applyWord_eq, eb, p.stop_eq]
  rw [el, eb, ee] at eq
  have ok : bcond .BGEU ((rounded b v).get 14) ((rounded b v).get 13) = false := by
    change (!(direct (table b)).ult (stop b)) = false
    have lt := p.lessStop limit (i := 0) (Nat.zero_le _)
    have hn : 0 < wordCount b := Nat.lt_of_lt_of_le (by omega) p.words.2
    rw [ptr_zero, decide_eq_true hn] at lt
    rw [lt]
    rfl
  unfold rounded at ok
  rw [eq, branch (pc := fillStart+0x2a) (k := 0x26) ok]
  rfl

theorem fillWord (h : FillArgs b r) (m : Memory) :
    program.step b.ram (fillStart+0x2e) ⟨rounded b (aligned (table b) r),m⟩ =
      some (fillPC, ⟨prepared b r,m⟩) := by
  have eq : program.step b.ram (fillStart+0x2e) ⟨rounded b (aligned (table b) (r.set 11 0)),m⟩ =
      some (fillPC, ⟨prepared b (r.set 11 0),m⟩) := by kernel_rfl
  rw [set_known _ _ _ h.zero] at eq
  exact eq

theorem run {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (limit : copiesStart b ≤ linearLimit)
    (h : FillArgs b r) (m : Memory) :
    program.run b.ram fillStart ⟨r,m⟩ 4 = some (fillPC, ⟨prepared b r,m⟩) ∧
      FillRegs b 0 (prepared b r) ∧ (prepared b r).get 3 = r.get 3 := by
  refine ⟨first (length p multi h m) (first (align p h m) (first (prepare p multi limit h m)
    (first (fillWord h m) rfl))), ?_, rfl⟩
  exact ⟨⟨⟨h.sp,h.count,h.page,h.todo⟩,h.link,h.tablePtr,h.linear⟩,
    rfl,rfl,(ptr_zero b).symm,rfl⟩

end FillEntry
end M0.Runtime.Allocation
