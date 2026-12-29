import M0.Code.Advance
import M0.Runtime.Allocation.StatusCheck

/-! Parse a present status property. The name pointer is tested for
presence before dereferencing its value as a string. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Usable

def string (r : RegMap) (st : Bytes) :=
  let q := (r.set 10 (read st 0x3cf0 8)).set 10 localSP
  (q.set 1 (PcRel.upper (rv_next% statusRet [3]) KA.nodeString)).set 1 statusDone

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

/-- A missing status skips the string conversion and goes straight to
the MMU query. A present name is checked before the value is read. -/
theorem statusName {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i)
    (missing : Bool) (test : bcond .BEQ (read st 0x3cf0 8) 0 = missing) :
    let u := r.set 10 (read st 0x3cf0 8)
    program.run b.ram statusRet (frame r st m) 1 =
        some ((if missing then mmuPC else (rv_next% statusRet [2])),frame u st m) ∧
      Saved b u st m i := by
  let u := r.set 10 (read st 0x3cf0 8)
  change bcond .BEQ (u.get 10) (u.get 0) = missing at test
  refine ⟨?_,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
  change program.run (Cpus.context p).bank _ _ _ = _
  rw [one Blocks.usableHarts_at11]
  simp only [sites,Blocks.usableHarts_at11,basic,Option.getD_some]
  rw [Ascii.restore (Cpus.context p) 10 0x3cf0 0 (rv_next% statusRet [1]) (read st 0x3cf0 8) h.stack
    (by decide) (by decide +kernel) rfl]
  change Early.run _ (frame u st m) _ _ = _
  cases missing
  · rw [Node.branch .BEQ 10 0 0x6c false (rv_next% statusRet [2]) test]; rfl
  rw [Node.branch .BEQ 10 0 0x6c true mmuPC test]
  rfl

theorem found {n : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i) (data : Found st 0x3cf0 a n) :
    program.run b.ram statusRet (frame r st m) 2 = some (KA.nodeString,frame (string r st) st m) ∧
      Saved b (string r st) st m i ∧ AsStr.Args (string r st) st 0x3cd0 0x3cf0 a n := by
  let u := r.set 10 (read st 0x3cf0 8)
  obtain ⟨head,_⟩ := statusName p h false (beq_eq_false_iff_ne.mpr data.name)
  have tail : program.run b.ram (rv_next% statusRet [2]) (frame u st m) 1 =
      some (KA.nodeString,frame (string r st) st m) := by
    have e : program.run b.ram (rv_next% statusRet [2]) (frame ((r.set 2 localSP).set 10 (read st 0x3cf0 8)) st m) 1 =
        some (KA.nodeString,frame (string (r.set 2 localSP) st) st m) := by kernel_rfl
    rw [set_known _ _ _ h.stack] at e
    exact e
  refine ⟨transfer head tail,⟨h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩,h.stack,rfl,?_,?_,?_,?_,?_,?_,data.ptr,data.size⟩
  all_goals first | change statusDone.toNat % 2 = 0; decide +kernel | decide +kernel

/-- The parser has already validated the property name. Convert the
value and keep the returned length for the compiled status dispatch. -/
theorem readStatus {n size : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i)
    (data : Found st 0x3cf0 a size) (val : AsStr.Value b.ram m a size n) :
    ∃ k t s, program.run b.ram statusRet (frame r st m) k = some (statusDone,frame t s m) ∧
      Saved b t s m i ∧ t.get 10 = a ∧ t.get 11 = Ascii.idx n ∧
      (∀ j, 0x3cf0 ≤ j → s j = st j) := by
  obtain ⟨left,live,args⟩ := found p h data
  obtain ⟨k,u,s,str,post⟩ := AsStr.run (Cpus.context p) args val
  exact ⟨_,u,s,transfer left str,live.string post,post.ptr,post.len,fun j hj =>
    post.kept j (Or.inr hj)⟩

def shortPC := rv_pc% KA.usableHarts [19]

theorem sizeBranch (h : Saved b r st m i) (nz : r.get 10 ≠ 0) (four : Bool)
    (test : bcond .BEQ ((r.set 12 4).get 11) ((r.set 12 4).get 12) = four) :
    program.run b.ram statusDone (frame r st m) 2 =
        some ((if four then comparePC else shortPC),frame (r.set 12 4) st m) ∧
      Saved b (r.set 12 4) st m i := by
  have head : program.run b.ram statusDone (frame r st m) 1 =
      some ((rv_next% statusDone [1]),frame r st m) := by
    have cond : bcond .BEQ (r.get 10) (r.get 0) = false := beq_eq_false_iff_ne.mpr nz
    rw [one Blocks.usableHarts_at16]
    simp only [sites,Blocks.usableHarts_at16,basic,Option.getD_some]
    rw [Node.branch .BEQ 10 0 0x24 false (rv_next% statusDone [1]) cond]
    rfl
  have tail : program.run b.ram (rv_next% statusDone [1]) (frame r st m) 1 =
      some ((if four then comparePC else shortPC),frame (r.set 12 4) st m) := by
    rw [one Blocks.usableHarts_at17]
    simp only [sites,Blocks.usableHarts_at17,basic,Option.getD_some]
    rw [core (rv_next% statusDone [2]) 12 4]
    cases four
    · rw [Node.branch .BEQ 11 12 0x2a false shortPC test]; rfl
    rw [Node.branch .BEQ 11 12 0x2a true comparePC test]
    rfl
  exact ⟨transfer head tail,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩

def shortComparePC := rv_pc% KA.usableHarts [21]
def shortRejectPC := rv_pc% KA.usableHarts [28]

/-- A string whose length is neither four nor two bypasses all
character loads. The two-byte case continues to the "ok" comparison. -/
theorem otherLength (h : Saved b r st m i) (nz : r.get 10 ≠ 0) (diff : r.get 11 ≠ 4)
    (reject : Bool) (test : bcond .BNE (r.get 11) 2 = reject) :
    let t := (r.set 12 4).set 12 2
    program.run b.ram statusDone (frame r st m) 3 =
        some ((if reject then shortRejectPC else shortComparePC),frame t st m) ∧
      Saved b t st m i := by
  obtain ⟨first,live⟩ := sizeBranch h nz false (beq_eq_false_iff_ne.mpr diff)
  have tail : program.run b.ram shortPC (frame (r.set 12 4) st m) 1 =
      some ((if reject then shortRejectPC else shortComparePC),
        frame ((r.set 12 4).set 12 2) st m) := by
    rw [one Blocks.usableHarts_at19]
    simp only [sites,Blocks.usableHarts_at19,basic,Option.getD_some]
    rw [core (rv_next% shortPC [1]) 12 2]
    change bcond .BNE (((r.set 12 4).set 12 2).get 11) (((r.set 12 4).set 12 2).get 12) =
      reject at test
    cases reject
    · rw [Node.branch .BNE 11 12 0x1a false shortComparePC test]; rfl
    rw [Node.branch .BNE 11 12 0x1a true shortRejectPC test]
    rfl
  exact ⟨transfer first tail,live.stack,live.node,live.link,
    ⟨rfl,live.live.gp,live.live.count,live.live.cpu,live.live.type,live.live.fromPtr,live.live.toPtr,
      live.live.threshold,live.live.marker,live.live.three⟩,live.data⟩

theorem length (h : Saved b r st m i) (nz : r.get 10 ≠ 0) (len : r.get 11 = 4) :
    program.run b.ram statusDone (frame r st m) 2 = some (comparePC,frame (r.set 12 4) st m) ∧
      Saved b (r.set 12 4) st m i :=
  sizeBranch h nz true (beq_iff_eq.mpr len)

inductive Two (bank : RamBank) (m : Memory) (a : PAddr) : Bool → Prop where
  | bytes {x y : BitVec 8}
      (first : ∀ st, ByteAt bank st m a x) (second : ∀ st, ByteAt bank st m (a+1) y) :
      Two bank m a (pair x y == 0x6b6f)

def afterOk (r : RegMap) (x y : BitVec 8) :=
  let u := ((r.set 11 (BitVec.setWidth 64 y)).set 10 (BitVec.setWidth 64 x)).set 11 (BitVec.setWidth 64 y <<< 8)
  ((u.set 12 0x7000).set 10 (pair x y)).set 11 0x6b6f

theorem compareOk {yes : Bool} (h : Saved b r st m i) (ptr : r.get 10 = a) (ok : Two b.ram m a yes) :
    ∃ t, program.run b.ram shortComparePC (frame r st m) 1 =
      some ((if yes then mmuPC else shortRejectPC),frame t st m) ∧ Saved b t st m i := by
  cases ok
  rename_i x y first second
  let u := r.set 11 (BitVec.setWidth 64 y)
  let result := afterOk r x y
  have e₁ : effective r 10 1 = a+1 := by rw [effective,ptr]; rfl
  have e₂ : effective u 10 0 = a := by
    change r.get 10 + 0#64 = _
    rw [BitVec.add_zero,ptr]
  refine ⟨result,?_,h.stack,h.node,h.link,
    ⟨rfl,h.live.gp,h.live.count,h.live.cpu,h.live.type,h.live.fromPtr,h.live.toPtr,
      h.live.threshold,h.live.marker,h.live.three⟩,h.data⟩
  rw [one Blocks.usableHarts_at21]
  simp only [sites,Blocks.usableHarts_at21,basic,Option.getD_some]
  rw [byteLoad false 11 10 1 (rv_next% shortComparePC [1]) (second st) e₁]
  change Early.run _ (frame u st m) _ _ = _
  rw [byteLoad false 10 10 0 (rv_next% shortComparePC [2]) (first st) e₂]
  unfold u
  rw [core (rv_next% shortComparePC [3]) 11 (withWord (BitVec.setWidth 64 y) (· <<< 8)),withWord_eq,
      core (rv_next% shortComparePC [4]) 12 0x7000,core (rv_next% shortComparePC [5]) 10 (applyWord (· ||| ·) (BitVec.setWidth 64 x) (BitVec.setWidth 64 y <<< 8)),
      applyWord_eq,BitVec.or_comm,
      core (rv_next% shortComparePC [6]) 11 0x6b6f]
  change Early.run _ (frame result st m) _ _ = _
  have test : bcond .BEQ (result.get 10) (result.get 11) = (pair x y == 0x6b6f) := rfl
  cases eq : (pair x y == 0x6b6f)
  · rw [Node.branch .BEQ 10 11 0x40 false shortRejectPC (test.trans eq)]; rfl
  rw [Node.branch .BEQ 10 11 0x40 true mmuPC (test.trans eq)]
  rfl

inductive Status (bank : RamBank) (m : Memory) (a : PAddr) : Nat → Bool → Prop where
  | four {yes} (text : Four bank m a yes) : Status bank m a 4 yes
  | two {yes} (text : Two bank m a yes) : Status bank m a 2 yes
  | other {n} (four : Ascii.idx n ≠ 4) (two : Ascii.idx n ≠ 2) :
      Status bank m a n false

theorem toMmu {n : Nat} (h : Saved b r st m i) (ptr : r.get 10 = a) (nz : a ≠ 0)
    (len : r.get 11 = Ascii.idx n) (ok : Status b.ram m a n true) :
    ∃ k t, program.run b.ram statusDone (frame r st m) k = some (mmuPC,frame t st m) ∧
      Saved b t st m i := by
  cases ok with
  | four text =>
    obtain ⟨test,valid⟩ := length h (ptr ▸ nz) len
    obtain ⟨_,cmp,next'⟩ := compare valid ptr text
    exact ⟨_,_,transfer test cmp,next'⟩
  | two text =>
    obtain ⟨test,valid⟩ := otherLength h (ptr ▸ nz) (by rw [len]; decide) false
      (by rw [len]; rfl)
    obtain ⟨_,cmp,next'⟩ := compareOk valid ptr text
    exact ⟨_,_,transfer test cmp,next'⟩

theorem statusOkay {n size : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (h : Saved b r st m i)
    (data : Found st 0x3cf0 a size) (val : AsStr.Value b.ram m a size n) (nz : a ≠ 0)
    (ok : Status b.ram m a n true) :
    ∃ k t st', program.run b.ram statusRet (frame r st m) k = some (KA.cpuProperty,frame t st' m) ∧
      Saved b t st' m i ∧ Query t localSP localSP mmuKey 8 mmuRet ∧
      (∀ j, 0x3cf0 ≤ j → st' j = st j) := by
  obtain ⟨_,_,s,left,live,ptr,len,keep⟩ := readStatus p h data val
  obtain ⟨_,_,test,next'⟩ := toMmu live ptr nz len ok
  obtain ⟨last,final⟩ := query next'
  exact ⟨_,_,s,transfer left (transfer test last),final.1,final.2,keep⟩

end Usable
end M0.Runtime.Allocation.Processors
