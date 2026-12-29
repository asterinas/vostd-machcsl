import M0.DeviceTree.Ascii.Aligned

/-! The aligned loop validates two doublewords at each visit, using
the high-bit mask fetched from the image. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

def bumpPC := rv_pc% KA.fromUtf8 [58]

def loaded (r : RegMap) (v x y : PAddr) :=
  let t := ((r.set 18 v).set 25 x).set 18 y
  let t := (t.set 26 (PcRel.upper (rv_pc% KA.fromUtf8 [53]) maskVA)).set 26 mask
  (t.set 18 (y ||| x)).set 18 0

variable {bank : RamBank} {r : RegMap} {m : Memory} {p : PAddr} {i n : Nat}

theorem wideStep (text : Text bank m p n) (h : Cursor r p n i) (hi : i + 16 ≤ n)
    (aligned : (atByte p i).toNat % 8 = 0) (st : Bytes) :
    ∃ t, program.run bank widePC (frame r st m) 1 = some (bumpPC,frame t st m) ∧
      Kept r t ∧ Cursor t p n i := by
  obtain ⟨x,y,a,b,c,e⟩ := text.pair st i hi aligned
  let v := atByte p i
  let t := loaded r v x y
  have addr : effective (r.set 18 v) 18 0 = v := by
    change v + 0#64 = v
    rw [BitVec.add_zero]
  have following : effective ((r.set 18 v).set 25 x) 18 8 = v+8 := rfl
  have am : effective ((((r.set 18 v).set 25 x).set 18 y).set 26
      (PcRel.upper (rv_pc% KA.fromUtf8 [53]) maskVA)) 26 (PcRel.lo12 (rv_pc% KA.fromUtf8 [53]) maskVA) = maskVA := by
    change (PcRel.upper (rv_pc% KA.fromUtf8 [53]) maskVA) + BitVec.signExtend 64 (PcRel.lo12 (rv_pc% KA.fromUtf8 [53]) maskVA) = maskVA
    decide +kernel
  refine ⟨t,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.ptr,h.size,h.pos,h.start,h.stop,h.last⟩
  rw [one Blocks.fromUtf8_at50]
  simp only [sites,Blocks.fromUtf8_at50,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [51]) 18 (applyWord (· + ·) (r.get 11) (r.get 13)),
    applyWord_eq,h.ptr,h.pos]
  change Early.run _ (frame (r.set 18 v) st m) _ _ = _
  rw [longLoad 25 18 0 (rv_pc% KA.fromUtf8 [52]) a addr,
    longLoad 18 18 8 (rv_pc% KA.fromUtf8 [53]) b following,
    core (rv_pc% KA.fromUtf8 [54]) 26 (PcRel.upper (rv_pc% KA.fromUtf8 [53]) maskVA),
    longLoad 26 26 (PcRel.lo12 (rv_pc% KA.fromUtf8 [53]) maskVA) (rv_pc% KA.fromUtf8 [55]) c am,
    core (rv_pc% KA.fromUtf8 [56]) 18 (applyWord (· ||| ·) y x),applyWord_eq,
    core (rv_pc% KA.fromUtf8 [57]) 18 (applyWord (· &&& ·) (y ||| x) mask),applyWord_eq,e]
  rfl

theorem advanceWide (bank : RamBank) (h : Cursor r p n i) (hi : i + 16 ≤ n)
    (hn : n < 2^64) (st : Bytes) (m : Memory) :
    program.run bank bumpPC (frame r st m) 1 =
      some (if i+16 < n-15 then widePC else switchPC,frame (r.set 13 (idx (i+16))) st m) := by
  let t := r.set 13 (idx (i+16))
  have hc : bcond .BLTU (t.get 13) (t.get 15) = decide (i+16 < n-15) := by
    change (idx (i+16)).ult (r.get 15) = _
    rw [h.stop,ult (by omega) (by omega)]
  have following : idx i + 16 = idx (i+16) := by simp [idx,BitVec.ofNat_add]
  rw [one Blocks.fromUtf8_at58]
  simp only [sites,Blocks.fromUtf8_at58,basic,Option.getD_some]
  rw [core (rv_pc% KA.fromUtf8 [59]) 13 (applyWord (· + ·) (r.get 13) 16),applyWord_eq,h.pos,following]
  split
  · rename_i less
    rw [branch .BLTU 13 15 (-0x22) true widePC (hc.trans (decide_eq_true less))]
    rfl
  rename_i more
  rw [branch .BLTU 13 15 (-0x22) false switchPC (hc.trans (decide_eq_false more))]
  rfl

theorem wide {r : RegMap} {i : Nat} (text : Text bank m p n) (h : Cursor r p n i)
    (hi : i + 16 ≤ n) (al : (atByte p i).toNat % 8 = 0) (st : Bytes) :
    ∃ blocks t, program.run bank widePC (frame r st m) blocks = some (resultPC,frame t st m) ∧
      Kept r t := by
  obtain ⟨u,a,k,inv⟩ := wideStep text h hi al st
  have b := advanceWide bank inv hi text.small st m
  let q := u.set 13 (idx (i+16))
  have c : Cursor q p n (i+16) := ⟨inv.ptr,inv.size,rfl,inv.start,inv.stop,inv.last⟩
  have keep : Kept r q := k.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  split at b
  · obtain ⟨_,_,exec,rest⟩ := wide text c (by omega) (again al) st
    exact ⟨_,_,Program.chain (Program.chain a b) exec,keep.trans rest⟩
  obtain ⟨_,_,exec,rest⟩ := finish text c hi st
  exact ⟨_,_,Program.chain (Program.chain a b) exec,keep.trans rest⟩
termination_by n - i
decreasing_by omega

end M0.Runtime.Ascii
