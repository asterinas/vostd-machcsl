import M0.Code.Advance
import M0.Runtime.Geometry.Emit.Spec

/-! The capacity guard, address calculation, four stores and loop branch
at normalizeRegions + 0x2d6 through +0x306. -/
namespace M0.Runtime.Geometry.Normalize
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

def setup (k : Nat) (p : EmitSlot) (r : RegMap) (x z h : Addr) :=
  ((regsFor k r (word p.index) x h).set 7 p.tag).set 29 z

private def pick (pc : Addr) : Bool := pc == (rv_next% base [259])

def headOps := Merge.normalizeRegions_at246 ++ Merge.normalizeRegions_at247.take 4
def storeOps := (Merge.normalizeRegions_at247.drop 4).take 7
def endOps := Merge.normalizeRegions_at247.drop 11
def storePC := rv_next% base [251]
def endPC := rv_next% base [258]

def dest (p : EmitSlot) := tmp + word (p.index * 24)

private def scaled (n : Addr) :=
  applyWord (· + ·) (withWord n (· <<< 4)) (withWord n (· <<< 3))

private theorem scale : ∀ j : Fin 512, let n := word j.val
    bcond .BLTU 511 n = false ∧ scaled n = word (j.val * 24) := by decide +kernel

private theorem offset (k : Nat) (p : EmitSlot) (r : RegMap) (x z h : Addr) (m : Memory) :
    obligations (fun pc => pc == emit) storePC
      (fun s => preparedFor k m (word (p.index * 24)) x h z p.tag s ∧ s.regs.get 30 = dest p)
      emit ⟨setup k p r x z h,m⟩ headOps := by
  let n := word p.index
  have eq : obligations (fun pc => pc == emit) storePC
      (fun s => preparedFor k m (word (p.index * 24)) x h z p.tag s ∧ s.regs.get 30 = dest p)
      emit ⟨setup k p r x z h,m⟩ headOps =
      (bcond .BLTU 511 n = false ∧
       (restored k ∧ scaled n = word (p.index * 24) ∧ x = x ∧ h = h ∧ z = z ∧ p.tag = p.tag ∧ m = m) ∧
       applyWord (· + ·) tmp (scaled n) = dest p) := by unfold n; kernel_rfl
  obtain ⟨ok,hn⟩ := scale ⟨p.index,p.within⟩
  rw [eq]
  refine ⟨ok,⟨restored_ok k,hn,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  rw [applyWord_eq, show scaled n = word (p.index*24) from hn]
  rfl

private def slot (va : Addr) (k n : Nat) :=
  let s := Span.mk (phys tmp) 0x3008 (fun _ => 0)
  legal va n = true ∧ s.covers (physical va) n = true ∧ s.offset (physical va) = k

private theorem offsets (p : EmitSlot) :
    slot (dest p + 0) (p.index * 24) 8 ∧
    slot (dest p + 8) (p.index * 24 + 8) 8 ∧
    slot (dest p + 16) (p.index * 24 + 16) 1 ∧
    slot (tmp + 0x3000) 0x3000 8 := by
  have bounds : ∀ j : Fin 512, let a := tmp + word (j.val * 24)
      slot (a + 0) (j.val * 24) 8 ∧ slot (a + 8) (j.val * 24 + 8) 8 ∧
      slot (a + 16) (j.val * 24 + 16) 1 ∧ slot (tmp + 0x3000) 0x3000 8 := by
    unfold slot
    decide +kernel
  exact bounds ⟨p.index,p.within⟩

def atSlot (k : Nat) (p : EmitSlot) (r : RegMap) (x z h : Addr) :=
  (((regsFor k r (word (p.index * 24)) x h).set 7 p.tag).set 29 z).set 30 (dest p)

def written (p : EmitSlot) (r : RegMap) (x z : Addr) :=
  ((r.set 28 (word p.index)).set 15 (z-x)).set 11 (word (p.index+1))

private theorem beforeCount (p : EmitSlot) (xs : Bytes) (x : Addr) :
    read (write xs (p.index * 24) 8 x) 0x3000 8 = read xs 0x3000 8 := by
  exact readDisjoint _ _ _ _ _ _ (.inl (by have := p.within; omega))

private theorem advance (k : Nat) (p : EmitSlot) (r : RegMap) (x z h : Addr) (m : Memory) (tail : List Site) :
    let q := atSlot k p r x z h
    Early.run (rv_next% base [253]) ⟨q.set 28 (word p.index),m⟩ (normalizeRegions_at247[6] :: normalizeRegions_at247[7] :: tail) =
    Early.run (rv_next% base [255]) ⟨written p q x z,m⟩ tail := by
  dsimp only
  have h :
      let q := atSlot k p r x z h
      Early.run (rv_next% base [253]) ⟨q.set 28 (word p.index),m⟩ (normalizeRegions_at247[6] :: normalizeRegions_at247[7] :: tail) =
      Early.run (rv_next% base [255])
        ⟨((q.set 28 (word p.index)).set 15 (applyWord (· - ·) z x)).set 11
          (applyWord (· + ·) (word p.index) 1),m⟩ tail := by
    dsimp only
    kernel_rfl
  dsimp only at h
  rw [applyWord_eq, applyWord_eq, show word p.index + 1 = word (p.index+1) by
    rw [word, word, BitVec.ofNat_add]; rfl] at h
  exact h

private theorem store (k : Nat) (p : EmitSlot) (r : RegMap) (x z h : Addr) (xs dst : Bytes)
    (hn : read xs 0x3000 8 = word p.index) :
    let q := atSlot k p r x z h
    Early.run storePC ⟨q,work xs dst⟩ storeOps =
      some (endPC,⟨written p q x z,work (deposit p xs x (z-x)) dst⟩) := by
  dsimp only
  obtain ⟨ha,hb,hc,hd⟩ := offsets p
  rw [show storeOps = [normalizeRegions_at247[4],normalizeRegions_at247[5],normalizeRegions_at247[6],normalizeRegions_at247[7],normalizeRegions_at247[8],normalizeRegions_at247[9],normalizeRegions_at247[10]] by rfl]
  unfold work
  refine Eq.trans (run_store .sd 30 15 0 (dest p + 0)
    (rv_next% base [252]) (p.index * 24) (by kernel_rfl) rfl (by kernel_rfl)
    (by rfl) ha.1 ha.2.1 ha.2.2) ?_
  refine Eq.trans (run_ld 28 12 0 (tmp + 0x3000)
    (rv_next% base [253]) 0x3000 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (by decide) hd.1 hd.2.1 hd.2.2) ?_
  change Early.run _ ⟨(atSlot k p r x z h).set 28 (read (write xs (p.index * 24) 8 x) 0x3000 8),_⟩ _ = _
  rw [beforeCount,hn]
  rw [advance]
  refine Eq.trans (run_store .sd 12 11 0 (tmp + 0x3000)
    (rv_next% base [256]) 0x3000 (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) hd.1 hd.2.1 hd.2.2) ?_
  refine Eq.trans (run_store .sd 30 15 8 (dest p + 8)
    (rv_next% base [257]) (p.index*24+8) (by kernel_rfl) rfl (by kernel_rfl)
    (by rfl) hb.1 hb.2.1 hb.2.2) ?_
  refine Eq.trans (run_store .sb 30 7 16 (dest p + 16)
    endPC (p.index*24+16) (by kernel_rfl) rfl (by kernel_rfl)
    (by rfl) hc.1 hc.2.1 hc.2.2) ?_
  rfl

private theorem again (k : Nat) (p : EmitSlot) (r : RegMap) (m : Memory) (x z h : Addr) :
    let n := word (p.index + 1)
    obligations pick (after p) (fun s => stageFor k m n z h s ∧ s.regs.get 28 = word p.index) endPC
        ⟨written p (atSlot k p r x z h) x z,m⟩ endOps =
      (bcond .BLTU z h = p.more ∧ (restored k ∧ n = n ∧ mv z = z ∧ h = h ∧ m = m) ∧ word p.index = word p.index) := by
  dsimp only
  rcases p with ⟨i,hi,t,m⟩
  cases m <;> kernel_rfl

theorem chain {pc mid pf : Addr} {s t : Early.State} {ops tail : List Site} {Q : Early.State → Prop}
    (h : Early.run pc s ops = some (mid,t))
    (k : ∃ u, Early.run mid t tail = some (pf,u) ∧ Q u) :
    ∃ u, Early.run pc s (ops ++ tail) = some (pf,u) ∧ Q u := by
  rw [Early.run_append,h]
  exact k

theorem emitSlot {k : Nat} (p : EmitSlot) (xs dst : Bytes) {x z h : Addr} {s : Early.State}
    (hs : preparedFor k (work xs dst) (word p.index) x h z p.tag s)
    (hn : read xs 0x3000 8 = word p.index)
    (hc : bcond .BLTU z h = p.more) :
    ∃ t, Early.run emit s push = some (after p,t) ∧
      stageFor k (work (deposit p xs x (z-x)) dst) (word (p.index + 1)) z h t ∧ t.regs.get 28 = word p.index := by
  obtain ⟨r,m⟩ := s
  obtain ⟨ok,h11,h15,h18,h29,h7,hm⟩ := hs
  dsimp only at h11 h15 h18 h29 h7 hm ok
  have eq := offset k p r x z h (work xs dst)
  unfold setup at eq
  rw [regsFor_eq ok h11 h15 h18,set_known r _ _ h7,set_known r _ _ h29] at eq
  obtain ⟨⟨u,v⟩,run,pre,hd⟩ := Conditions.sound eq
  rw [hm, show push = headOps ++ (storeOps ++ endOps) by kernel_rfl]
  refine chain run ?_
  obtain ⟨ok',h11',h15',h18',h29',h7',hm'⟩ := pre
  dsimp only at h11' h15' h18' h29' h7' hm' ok' hd
  have e : atSlot k p u x z h = u := by
    rw [atSlot,regsFor_eq ok' h11' h15' h18',set_known u _ _ h7',set_known u _ _ h29',
      set_known u _ _ hd]
  have storeOK := store k p u x z h xs dst hn
  dsimp only at storeOK
  rw [e] at storeOK
  rw [hm']
  refine chain storeOK ?_
  have endOK := again k p u (work (deposit p xs x (z-x)) dst) x z h
  rw [e] at endOK
  have mvz : mv z = z := by rw [mv,applyWord_eq]; apply BitVec.zero_add
  exact Conditions.sound (Eq.mpr endOK ⟨hc,⟨restored_ok k,rfl,mvz,rfl,rfl⟩,rfl⟩)

end M0.Runtime.Geometry.Normalize
