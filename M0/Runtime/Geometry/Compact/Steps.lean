import M0.Code.Advance
import M0.Runtime.Geometry.Compact.Spec

/-! Check the loop guards, the two moving pointers, the reload of the
original count, and the final count store and memcpy arguments. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private theorem below {i n : Nat} (h : i < n) (hn : n ≤ 513) :
    bcond .BGEU (word i) (word n) = false := by
  rw [bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact h

theorem first {r : RegMap} {n : Nat} (m : Memory) (hs : Start r n)
    (last : r.get 28 = word (n-1)) (lo : 2 ≤ n) (hi : n ≤ 512) :
    ∃ q, Early.run exit ⟨r,m⟩ enter = some (loopPC,⟨q,m⟩) ∧
      Scan q n 1 0 ∧ q.get 11 = word n := by
  let init (a : RegMap) :=
    let a := ((a.set 10 513).set 10 1).set 14 (tmp+40)
    (((a.set 15 tmp).set 16 513).set 17 511).set 13 1
  let t (a : RegMap) := Early.State.mk (init a) m
  have eq : obligations (fun _ => true) loopPC (fun s => s = t (startRegs r n)) exit
      ⟨startRegs r n,m⟩ enter =
      (bcond .BGEU (word n) 513 = false ∧ bcond .BEQ (word n) 0 = false ∧
        bcond .BNE (word n) 1 = true ∧ t (startRegs r n) = t (startRegs r n)) := by
    unfold t init; kernel_rfl
  have guards : ∀ i : Fin 513, 2 ≤ i.val →
      bcond .BEQ (word i.val) 0 = false ∧ bcond .BNE (word i.val) 1 = true := by decide +kernel
  obtain ⟨nz,ne⟩ := guards ⟨n,by omega⟩ lo
  rw [hs.eq] at eq
  obtain ⟨_,run,rfl⟩ := Conditions.sound (Eq.mpr eq
    ⟨below (n := 513) (by omega) (by decide),nz,ne,rfl⟩)
  exact ⟨init r,run,⟨hs.stack,hs.output,rfl,hs.addr,rfl,rfl,rfl,rfl,rfl,hs.capacity,last⟩,hs.length⟩

private def destAddr (a b : Addr) :=
  applyWord (· + ·) (applyWord (· + ·) (withWord a (· <<< 3)) (withWord a (· <<< 4))) b

private theorem scale : ∀ i : Fin 512,
    destAddr (word (i.val+1)) tmp = tmp + word (i.val*24+24) := by decide +kernel

theorem locate {r : RegMap} {n : Nat} {i j : Fin 512} (m : Memory)
    (s : Scan r n j.val i.val) (len : r.get 11 = word n) (more : j.val < n) (hi : n ≤ 512) :
    ∃ q, Early.run loopPC ⟨r,m⟩ header = some (comparePC,⟨q,m⟩) ∧
      Scan q n j.val i.val ∧ pointers q i j := by
  let a := r.get 13
  let q := (((r.set 11 (withWord a (· <<< 3))).set 5 (withWord a (· <<< 4))).set 11
    (applyWord (· + ·) (withWord a (· <<< 3)) (withWord a (· <<< 4)))).set 11 (destAddr a (r.get 15))
  let t := Early.State.mk q m
  have eq : obligations (fun _ => true) comparePC (fun u => u = t) loopPC ⟨r,m⟩ header =
      (bcond .BGEU (r.get 10) (r.get 11) = false ∧ t = t) := by unfold t q a; kernel_rfl
  rw [len,s.index] at eq
  obtain ⟨_,run,rfl⟩ := Conditions.sound (Eq.mpr eq ⟨below more (by omega),rfl⟩)
  refine ⟨q,run,⟨s.stack,s.output,s.index,s.addr,s.used,s.src,s.buffer,s.bound,s.limit,s.capacity,
    s.last⟩,?_,s.src⟩
  change destAddr (r.get 13) (r.get 15) = _
  rw [s.used,s.buffer,scale]


private theorem countPtr {r : RegMap} {n j k : Nat} (s : Scan r n j k) :
    effective r 12 0 = tmp + 0x3000 := by rw [effective,s.addr]; rfl

theorem advance {r : RegMap} {n j k : Nat} {xs : Bytes} (dst : Bytes) (s : Scan r n j k)
    (len : read xs 0x3000 8 = word n) (hi : n ≤ 512) :
    ∃ q, Early.run advancePC ⟨r,work xs dst⟩ normalizeRegions_at278 = some (loopPC,⟨q,work xs dst⟩) ∧
      Scan q n (j+1) k ∧ q.get 11 = word n := by
  let q := ((r.set 11 (word n)).set 10 (applyWord (· + ·) (r.get 10) 1)).set 14
    (applyWord (· + ·) (r.get 14) 24)
  let t := Early.State.mk q (work xs dst)
  have eq : obligations (fun _ => true) loopPC (fun u => u = t) (rv_next% base [279])
      ⟨r.set 11 (word n),work xs dst⟩ (normalizeRegions_at278.drop 1) =
      (bcond .BGEU (word n) (r.get 16) = false ∧ t = t) := by unfold t q; kernel_rfl
  rw [s.bound] at eq
  obtain ⟨_,run,rfl⟩ := Conditions.sound (Eq.mpr eq ⟨below (n := 513) (by omega) (by decide),rfl⟩)
  refine ⟨q,?_,⟨s.stack,s.output,?_,s.addr,s.used,?_,s.buffer,s.bound,s.limit,s.capacity,s.last⟩,rfl⟩
  · rw [show normalizeRegions_at278 = normalizeRegions_at278[0] :: normalizeRegions_at278.drop 1 by rfl]
    unfold work
    rw [run_ld 11 12 0 (tmp+0x3000) (rv_next% base [279]) 0x3000 (by kernel_rfl) rfl
      (by kernel_rfl) (countPtr s) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),len]
    exact run
  · change applyWord (· + ·) (r.get 10) 1 = _
    rw [applyWord_eq,s.index,word,word,BitVec.ofNat_add]
    rfl
  · change applyWord (· + ·) (r.get 14) 24 = _
    rw [applyWord_eq,s.src,BitVec.add_assoc,show (j+1) * 24+16 = j*24+16+24 by omega,
      word,word,BitVec.ofNat_add (x := j*24+16) (y := 24)]
    rfl

theorem storeCount {r : RegMap} {n j k : Nat} (xs dst : Bytes) (s : Scan r n j k) :
    ∃ t, Early.run donePC ⟨r,work xs dst⟩ normalizeRegions_at299 = some (Copy.entry,t) ∧
      Merge.check t.regs = true ∧ t.mem = work (count xs (k+1)) dst := by
  let m := work (count xs (k+1)) dst
  have eq : obligations (fun _ => false) Copy.entry (fun t => Merge.check t.regs = true ∧ t.mem = m)
      (rv_next% base [300]) ⟨((r.set 2 sp).set 8 Collect.output).set 19 0x3000,m⟩ (normalizeRegions_at299.drop 1) =
      (true = true ∧ m = m) := by kernel_rfl
  rw [set_known r _ _ s.stack,set_known r _ _ s.output,set_known r _ _ s.capacity] at eq
  rw [show normalizeRegions_at299 = normalizeRegions_at299[0] :: normalizeRegions_at299.drop 1 by rfl]
  unfold work
  rw [run_store .sd 12 13 0 (tmp+0x3000) (rv_next% base [300]) 0x3000 (by kernel_rfl) rfl
    (by kernel_rfl) (countPtr s) (by decide +kernel) (by decide +kernel) (by decide +kernel),s.used]
  exact Conditions.sound (Eq.mpr eq ⟨rfl,rfl⟩)

end M0.Runtime.Geometry.Normalize.Compact
