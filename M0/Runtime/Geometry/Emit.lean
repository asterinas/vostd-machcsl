import M0.Runtime.Geometry.Search

/-! Append a single region to the merger's scratch array. Splitting at
the first store and the loop branch lets the proof preserve the caller's
arbitrary bytes. Each of the three fields and the record count is updated
by a store at its checked physical offset. -/

namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

def push := Merge.b14 ++ Merge.b15
def exit := base + 0x306
def after (p : Pass) := if p.index == 5 then exit else cursor
def count (xs : Bytes) (n : Nat) := write xs 0x3000 8 (word n)
def deposit (p : Pass) (xs : Bytes) (x len : Addr) :=
  let off := p.index * 24
  let xs := write xs off 8 x
  let xs := count xs (p.index + 1)
  let xs := write xs (off + 8) 8 len
  write xs (off + 16) 1 (Store.value .sb p.tag)
def setup (p : Pass) (r : RegMap) (x z h : Addr) :=
  ((regs r (word p.index) x h).set 7 p.tag).set 29 z

private def pick (pc : Addr) : Bool := pc == (base + 0x302)


def headOps := Merge.b14 ++ Merge.b15.take 4
def storeOps := (Merge.b15.drop 4).take 7
def endOps := Merge.b15.drop 11
def storePC := base + 0x2e6
def endPC := base + 0x300

def dest (p : Pass) := tmp + word (p.index * 24)

private theorem offset (p : Pass) (r : RegMap) (x z h : Addr) (m : Memory) :
    let n := word (p.index * 24)
    obligations (fun _ => false) storePC
      (fun s => prepared m n x h z p.tag s ∧ s.regs.get 30 = dest p)
      emit ⟨setup p r x z h,m⟩ headOps =
      ((n = n ∧ x = x ∧ h = h ∧ z = z ∧ p.tag = p.tag ∧ m = m) ∧ dest p = dest p) := by
  dsimp only
  cases p <;> kernel_rfl

private def slot (va : Addr) (k n : Nat) :=
  let s := Span.mk (phys tmp) 0x3008 (fun _ => 0)
  legal va n = true ∧ s.covers (physical va) n = true ∧ s.offset (physical va) = k

private theorem offsets (p : Pass) :
    slot (dest p + 0) (p.index * 24) 8 ∧
    slot (dest p + 8) (p.index * 24 + 8) 8 ∧
    slot (dest p + 16) (p.index * 24 + 16) 1 ∧
    slot (tmp + 0x3000) 0x3000 8 := by
  cases p <;> unfold slot <;> decide +kernel

def atSlot (p : Pass) (r : RegMap) (x z h : Addr) :=
  (((regs r (word (p.index * 24)) x h).set 7 p.tag).set 29 z).set 30 (dest p)

def written (p : Pass) (r : RegMap) (x z : Addr) :=
  ((r.set 28 (word p.index)).set 15 (z-x)).set 11 (word (p.index+1))

private theorem beforeCount (p : Pass) (xs : Bytes) (x : Addr) :
    read (write xs (p.index * 24) 8 x) 0x3000 8 = read xs 0x3000 8 := by
  cases p <;> kernel_rfl

private theorem advance (p : Pass) (r : RegMap) (x z h : Addr) (m : Memory) (tail : List Site) :
    let q := atSlot p r x z h
    Early.run (base+0x2ee) ⟨q.set 28 (word p.index),m⟩ (b15[6] :: b15[7] :: tail) =
    Early.run (base+0x2f6) ⟨written p q x z,m⟩ tail := by
  dsimp only
  have h :
      let q := atSlot p r x z h
      Early.run (base+0x2ee) ⟨q.set 28 (word p.index),m⟩ (b15[6] :: b15[7] :: tail) =
      Early.run (base+0x2f6)
        ⟨((q.set 28 (word p.index)).set 15 (applyWord (· - ·) z x)).set 11 (word (p.index+1)),m⟩ tail := by
    dsimp only
    cases p <;> kernel_rfl
  dsimp only at h
  rw [applyWord_eq] at h
  exact h

private theorem store (p : Pass) (r : RegMap) (x z h : Addr) (xs dst : Bytes)
    (hn : read xs 0x3000 8 = word p.index) :
    let q := atSlot p r x z h
    Early.run storePC ⟨q,work xs dst⟩ storeOps =
      some (endPC,⟨written p q x z,work (deposit p xs x (z-x)) dst⟩) := by
  dsimp only
  obtain ⟨ha,hb,hc,hd⟩ := offsets p
  rw [show storeOps = [b15[4],b15[5],b15[6],b15[7],b15[8],b15[9],b15[10]] by rfl]
  unfold work
  refine Eq.trans (run_store .sd 30 15 0 (dest p + 0)
    (base + 0x2ea) (p.index * 24) (by kernel_rfl) rfl (by kernel_rfl)
    (by rfl) ha.1 ha.2.1 ha.2.2) ?_
  refine Eq.trans (run_ld 28 12 0 (tmp + 0x3000)
    (base + 0x2ee) 0x3000 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide) hd.1 hd.2.1 hd.2.2) ?_
  change Early.run _ ⟨(atSlot p r x z h).set 28 (read (write xs (p.index * 24) 8 x) 0x3000 8),_⟩ _ = _
  rw [beforeCount,hn]
  rw [advance]
  refine Eq.trans (run_store .sd 12 11 0 (tmp + 0x3000)
    (base + 0x2f8) 0x3000 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) hd.1 hd.2.1 hd.2.2) ?_
  refine Eq.trans (run_store .sd 30 15 8 (dest p + 8)
    (base + 0x2fc) (p.index*24+8) (by kernel_rfl) rfl (by kernel_rfl)
    (by rfl) hb.1 hb.2.1 hb.2.2) ?_
  refine Eq.trans (run_store .sb 30 7 16 (dest p + 16)
    endPC (p.index*24+16) (by kernel_rfl) rfl (by kernel_rfl)
    (by rfl) hc.1 hc.2.1 hc.2.2) ?_
  rfl

private theorem again (p : Pass) (r : RegMap) (m : Memory) (x z h : Addr) :
    let n := word (p.index + 1)
    obligations pick (after p) (fun s => stage m n z h s ∧ s.regs.get 28 = word p.index) endPC
        ⟨written p (atSlot p r x z h) x z,m⟩ endOps =
      (bcond .BLTU z h = (p.index != 5) ∧ (n = n ∧ mv z = z ∧ h = h ∧ m = m) ∧ word p.index = word p.index) := by
  dsimp only
  cases p <;> kernel_rfl

theorem chain {pc mid pf : Addr} {s t : Early.State} {ops tail : List Site} {Q : Early.State → Prop}
    (h : Early.run pc s ops = some (mid,t))
    (k : ∃ u, Early.run mid t tail = some (pf,u) ∧ Q u) :
    ∃ u, Early.run pc s (ops ++ tail) = some (pf,u) ∧ Q u := by
  rw [Early.run_append,h]
  exact k

private theorem insert (p : Pass) (xs dst : Bytes) {x z h : Addr} {s : Early.State}
    (hs : prepared (work xs dst) (word p.index) x h z p.tag s)
    (hn : read xs 0x3000 8 = word p.index)
    (hc : bcond .BLTU z h = (p.index != 5)) :
    ∃ t, Early.run emit s push = some (after p,t) ∧
      stage (work (deposit p xs x (z-x)) dst) (word (p.index + 1)) z h t ∧ t.regs.get 28 = word p.index := by
  obtain ⟨r,m⟩ := s
  unfold prepared at hs
  split at hs
  case isFalse => contradiction
  rename_i ok
  obtain ⟨h11,h15,h18,h29,h7,hm⟩ := hs
  dsimp only at h11 h15 h18 h29 h7 hm ok
  have eq := offset p r x z h (work xs dst)
  unfold setup at eq
  rw [regs_eq ok h11 h15 h18,set_known r _ _ h7,set_known r _ _ h29] at eq
  obtain ⟨⟨u,v⟩,run,pre,hd⟩ := Conditions.sound (Eq.mpr eq ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩)
  rw [hm, show push = headOps ++ (storeOps ++ endOps) by kernel_rfl]
  refine chain run ?_
  unfold prepared at pre
  split at pre
  case isFalse => contradiction
  rename_i ok'
  obtain ⟨h11',h15',h18',h29',h7',hm'⟩ := pre
  dsimp only at h11' h15' h18' h29' h7' hm' ok' hd
  have e : atSlot p u x z h = u := by
    rw [atSlot,regs_eq ok' h11' h15' h18',set_known u _ _ h7',set_known u _ _ h29',
      set_known u _ _ hd]
  have storeOK := store p u x z h xs dst hn
  dsimp only at storeOK
  rw [e] at storeOK
  rw [hm']
  refine chain storeOK ?_
  have endOK := again p u (work (deposit p xs x (z-x)) dst) x z h
  rw [e] at endOK
  have mvz : mv z = z := by rw [mv,applyWord_eq]; apply BitVec.zero_add
  exact Conditions.sound (Eq.mpr endOK ⟨hc,⟨rfl,mvz,rfl,rfl⟩,rfl⟩)

def update (p : Pass) (l : RegionLayout) (xs : Bytes) :=
  deposit p xs (word (p.begin l)) (word (p.finish l - p.begin l))

theorem updated (p : Pass) (l : RegionLayout) (xs : Bytes) :
    read (update p l xs) 0x3000 8 = word (p.index+1) := by
  cases p <;> kernel_rfl

theorem iteration {l : RegionLayout} (p : Pass) (v : l.Valid) (xs dst : Bytes) {s : Early.State}
    (hs : stage (work xs (data l dst)) (word p.index) (word (p.begin l)) (word l.ram.limit) s)
    (hn : read xs 0x3000 8 = word p.index) :
    ∃ t, Early.run cursor s (p.program ++ push) = some (after p,t) ∧
      stage (work (update p l xs) (data l dst)) (word (p.index+1)) (word (p.finish l)) (word l.ram.limit) t ∧
      t.regs.get 28 = word p.index := by
  obtain ⟨u,run,pre⟩ := search p v xs dst hs
  refine chain run ?_
  have a := v.low
  have b := v.before
  have c := v.kernel
  have d := v.gap
  have e := v.blob
  have f := v.after
  have g := v.top
  have le : p.begin l < p.finish l ∧ p.finish l ≤ l.ram.limit := by
    cases p <;> simp only [Pass.begin, Pass.finish] <;> omega
  have last : bcond .BLTU (word (p.finish l)) (word l.ram.limit) = (p.index != 5) := by
    rw [bcond]
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt g,bne_iff_ne]
    cases p <;> simp only [Pass.index,Pass.finish] <;> omega
  have q := insert p xs (data l dst) pre hn last
  have sub : word (p.finish l) - word (p.begin l) = word (p.finish l - p.begin l) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (Nat.le_of_lt le.1)
  rw [sub] at q
  exact q

end M0.Runtime.Geometry.Normalize
