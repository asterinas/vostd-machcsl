import M0.DeviceTree.Ascii.Wide

/-! Check leading bytes until an aligned pointer or the end of the
slice. This discharges each length test before starting wide loads. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

def checkPC := rv_pc% KA.fromUtf8 [46]
def skipPC := rv_pc% KA.fromUtf8 [41]
def choosePC := rv_pc% KA.fromUtf8 [49]

variable {bank : RamBank} {r : RegMap} {m : Memory} {p : PAddr} {i n : Nat}

theorem leading (text : Text bank m p n) (h : Cursor r p n i) (hi : i < n) (st : Bytes) :
    ∃ t, program.run bank leadPC (frame r st m) 1 = some (checkPC,frame t st m) ∧
      Kept r t ∧ Cursor t p n i := by
  obtain ⟨x,mem,ok⟩ := text.byte st i hi
  let u := r.set 18 (atByte p i)
  let t := u.set 18 (x.signExtend 64)
  have addr : effective u 18 0 = atByte p i := by
    change atByte p i + 0#64 = _
    rw [BitVec.add_zero]
  have hc : bcond .BLT (t.get 18) (t.get 0) = false := nonnegative ok
  refine ⟨t,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.ptr,h.size,h.pos,h.start,h.stop,h.last⟩
  rw [one Blocks.fromUtf8_at43]
  simp only [sites,Blocks.fromUtf8_at43,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [44]) 18 (applyWord (· + ·) (r.get 11) (r.get 13)),applyWord_eq,h.ptr,h.pos]
  change Early.run _ (frame u st m) _ _ = _
  rw [byteLoad true 18 18 0 (rv_pc% KA.fromUtf8 [45]) mem addr]
  change Early.run _ (frame t st m) _ _ = _
  rw [branch .BLT 18 0 0x56 false checkPC hc]
  rfl

theorem alignment (bank : RamBank) (h : Cursor r p n i) (st : Bytes) (m : Memory) :
    ∃ t, program.run bank checkPC (frame r st m) 1 =
      some (if low p i = 0 then choosePC else skipPC,frame t st m) ∧
      Kept r t ∧ Cursor t p n i := by
  let t := (r.set 18 (delta p - idx i)).set 18 (low p i)
  refine ⟨t,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.ptr,h.size,h.pos,h.start,h.stop,h.last⟩
  rw [one Blocks.fromUtf8_at46]
  simp only [sites,Blocks.fromUtf8_at46,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [47]) 18 (applyWord (· - ·) (r.get 14) (r.get 13)),applyWord_eq,h.start,h.pos,
    core (rv_pc% KA.fromUtf8 [48]) 18 (applyWord (· &&& ·) (delta p - idx i) 7),applyWord_eq]
  change Early.run _ (frame t st m) _ _ = _
  split
  · rename_i eq
    have hc : bcond .BNE (t.get 18) (t.get 0) = false := by
      change (low p i != (0 : PAddr)) = false
      rw [eq]
      rfl
    rw [branch .BNE 18 0 (-0x1a) false choosePC hc]
    rfl
  rename_i ne
  have hc : bcond .BNE (t.get 18) (t.get 0) = true := bne_iff_ne.mpr ne
  rw [branch .BNE 18 0 (-0x1a) true skipPC hc]
  rfl

theorem choose (text : Text bank m p n) (h : Cursor r p n i) (hi : i < n)
    (al : low p i = 0) (st : Bytes) :
    ∃ blocks t, program.run bank choosePC (frame r st m) blocks = some (resultPC,frame t st m) ∧
      Kept r t := by
  have hn := text.small
  have hc : bcond .BGEU (r.get 13) (r.get 15) = !decide (i < n-15) := by
    rw [bcond,h.pos,h.stop,ult (by omega) (by omega)]
  by_cases hh : i < n-15
  · have a : program.run bank choosePC (frame r st m) 1 = some (widePC,frame r st m) := by
      rw [one Blocks.fromUtf8_at49]
      simp only [sites,Blocks.fromUtf8_at49,basic,Option.getD_some]
      rw [branch .BGEU 13 15 0x2a false widePC (by rw [hc,decide_eq_true hh]; rfl)]
      rfl
    obtain ⟨_,_,exec,keep⟩ := wide text h (by omega) (aligned al) st
    exact ⟨_,_,Program.chain a exec,keep⟩
  have a : program.run bank choosePC (frame r st m) 1 = some (switchPC,frame r st m) := by
    rw [one Blocks.fromUtf8_at49]
    simp only [sites,Blocks.fromUtf8_at49,basic,Option.getD_some]
    rw [branch .BGEU 13 15 0x2a true switchPC (by rw [hc,decide_eq_false hh]; rfl)]
    rfl
  obtain ⟨_,_,exec,keep⟩ := finish text h (Nat.le_of_lt hi) st
  exact ⟨_,_,Program.chain a exec,keep⟩

end M0.Runtime.Ascii
