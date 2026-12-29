import M0.Code.Advance
import M0.Runtime.WriteStr.Proof
import M0.Runtime.Format.Loop

/-! Discharge the block obligations for the OSTD SBI writer. -/
namespace M0.Runtime.WriteStr
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Sbi Iris Iris.BI
open M0.Runtime.Format M0.Runtime.Format.Console

set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

def writerLayout : Layout :=
  ⟨writerPC,requestPC,writer,empty,Console.advance ++ again,Console.advance ++ done⟩

theorem start {bank : RamBank} {m : Memory} {r : RegMap} {x : BitVec 8}
    (nz : r.get 12 ≠ 0) (ok : legal (r.get 11) 1 bank = true)
    (word : Report.Word m (physical (r.get 11)) 1 x) :
    Early.run writerPC ⟨r,m⟩ writer bank = some (requestPC,⟨request r x,m⟩) := by
  have cond : bcond .BEQ (r.get 12) (r.get 0) = false := by
    rw [bcond]
    exact beq_eq_false_iff_ne.mpr nz
  have first : Early.run writerPC ⟨r,m⟩ [writer[0]] bank =
      some ((rv_next% writerPC [1]),⟨r,m⟩) := by
    have step := Allocation.branch (pc := writerPC) (npc := (rv_next% writerPC [1]))
      (cond := .BEQ) (k := 0x22) (bank := bank) (m := m) cond
    rw [Early.run,ite_eq_left (by kernel_rfl)]
    exact congrArg (fun y => y.bind fun q => Early.run q.1 q.2 [] bank) step
  apply run_chain first (ys := writer.drop 1)
  let u := applyWord (· + ·) 0 (r.get 11)
  let q := ((((r.set 13 u).set 10 0x44424000).set 12
    (applyWord (· + ·) (r.get 12) (r.get 11))).set 17 0x4442434e).set 16 2
  change Early.run (rv_next% writerPC [6]) ⟨q,m⟩ [writer[6]] bank = _
  have e : u = r.get 11 := by unfold u; rw [applyWord_eq]; exact BitVec.zero_add _
  have load := Allocation.load (op := .lbu) (r := q) (d := 10) (rs := 13) (k := 0)
    (pc := (rv_next% writerPC [6])) (npc := requestPC) (va := r.get 11)
    (by change u + 0#64 = _; rw [e]; exact BitVec.add_zero _) rfl ok word (by decide)
  rw [Early.run,ite_eq_left (by kernel_rfl)]
  refine (congrArg (fun y => y.bind fun p => Early.run p.1 p.2 [] bank) load).trans ?_
  unfold q
  rw [e,applyWord_eq]
  rfl

/-- Keep address arithmetic out of large caller register expressions. -/
def requestAt (r : RegMap) (p n : PAddr) (x : BitVec 8) :=
  let q := (((r.set 13 p).set 10 0x44424000).set 12 (p+n)).set 17 0x4442434e
  (q.set 16 2).set 10 (BitVec.setWidth 64 x)

theorem request_eq {r : RegMap} {p n : PAddr} (hp : r.get 11 = p) (hn : r.get 12 = n)
    (x : BitVec 8) : request r x = requestAt r p n x := by
  unfold request limit requestAt
  rw [hp,hn,BitVec.add_comm n p]

theorem startAt {bank : RamBank} {m : Memory} {r : RegMap} {x : BitVec 8} {p n : PAddr}
    (hp : r.get 11 = p) (hn : r.get 12 = n) (nz : n ≠ 0)
    (ok : legal p 1 bank = true) (word : Report.Word m (physical p) 1 x) :
    Early.run writerPC ⟨r,m⟩ writer bank = some (requestPC,⟨requestAt r p n x,m⟩) := by
  rw [← request_eq hp hn]
  exact start (hn ▸ nz) (hp ▸ ok) (hp ▸ word)

theorem zero {r : RegMap} (m : Memory) (bank : RamBank) (z : r.get 12 = 0) :
    Early.run writerPC ⟨r,m⟩ empty bank = some (target r,⟨r.set 10 0,m⟩) := by
  have cond : bcond .BEQ (r.get 12) (r.get 0) = true := by rw [bcond,z]; rfl
  have first : Early.run writerPC ⟨r,m⟩ [empty[0]] bank =
      some ((rv_next% writerPC [11]),⟨r,m⟩) := by
    have step := Allocation.branchTaken (pc := writerPC) (npc := (rv_next% writerPC [1]))
      (cond := .BEQ) (k := 0x22) (dest := (rv_next% writerPC [11])) (bank := bank) (m := m) cond
    rw [Early.run,ite_eq_left (by kernel_rfl)]
    exact congrArg (fun y => y.bind fun q => Early.run q.1 q.2 [] bank) step
  apply run_chain first (ys := empty.drop 1)
  change some (withWord (r.get 1) (fun v => jumpPc (v+0#64)),Early.State.mk (r.set 10 0) m) = _
  rw [withWord_eq,BitVec.add_zero]
  rfl

theorem linked : Blocks writerLayout where
  fetch := by intro board win; exact ⟨BootWindow.ram (by decide +kernel),by decide +kernel⟩
  start := start
  empty := zero
  more err val live ne ok word := loopStep live err val ne ok word
  last err val m bank live eq := lastStep live err val eq

theorem writeStrWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}
    {img : Image} {r : RegMap} {c : MConf} {m : Memory} {bank : RamBank}
    {xs : List (BitVec 8)} {K : IProp GF} (access : ∀ c, Config (GF := GF) c → Access cpu c K)
    (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : bank.Within machine.ram) (hw : codeOK img (writerLayout.rows xs) = true)
    (hc : Config (GF := GF) c) (hr : Ready c) (args : Args bank m r xs) :
    Contract writerLayout cpu c vec F img r m xs K :=
  valid access linked hs hd sub hw hc hr args

/-- Use known ABI arguments at a call site without reducing the caller's
entire symbolic register file when constructing the continuation. -/
theorem nonemptyWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}
    {img : Image} {r : RegMap} {c : MConf} {m : Memory} {bank : RamBank}
    {p n dest stop : PAddr} {x : BitVec 8} {xs : List (BitVec 8)}
    {K : IProp GF} (access : ∀ c, Config (GF := GF) c → Access cpu c K)
    (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : bank.Within machine.ram) (hw : codeOK img (Early.code writer ++ Console.code) = true)
    (hc : Config (GF := GF) c) (hr : Ready c) (args : Args bank m r (x :: xs))
    (hp : r.get 11 = p) (hn : r.get 12 = n) (endPtr : p+n = stop) (ra : target r = dest) :
    windows img (Early.code writer ++ Console.code) ∗ sConf cpu (DFrac.own 1) c ∗
      clockCells cpu ∗ pcIs cpu writerPC ∗ K ∗ (Early.State.mk r m).own cpu ∗
      trap cpu vec ∗ F ∗ (∀ w, Binary.resumeAt K cpu (post c requestPC) dest
        iprop((Early.State.mk (sent (requestAt r p n x) stop w) m).own cpu ∗ trap cpu vec ∗ F))
        ⊢ wpLoop cpu := by
  have h := writeStrWith (xs := x :: xs) (img := img) access hs hd sub hw hc hr args
  have bound : limit r = stop := by
    unfold limit
    rw [hp,hn,BitVec.add_comm,endPtr]
  unfold Contract at h
  simp only [result,request_eq hp hn,bound,ra] at h
  exact h

theorem writeStr [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}
    {img : Image} {r : RegMap} {c : MConf} {m : Memory} {bank : RamBank}
    {xs : List (BitVec 8)} (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : bank.Within machine.ram) (hw : codeOK img (writerLayout.rows xs) = true)
    (hc : Config (GF := GF) c) (hr : Ready c) (args : Args bank m r xs) :
    Contract writerLayout cpu c vec F img r m xs :=
  writeStrWith (fun _ c => Access.boot cpu c) hs hd sub hw hc hr args

theorem nonempty [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}
    {img : Image} {r : RegMap} {c : MConf} {m : Memory} {bank : RamBank}
    {p n dest stop : PAddr} {x : BitVec 8} {xs : List (BitVec 8)}
    (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : bank.Within machine.ram) (hw : codeOK img (Early.code writer ++ Console.code) = true)
    (hc : Config (GF := GF) c) (hr : Ready c) (args : Args bank m r (x :: xs))
    (hp : r.get 11 = p) (hn : r.get 12 = n) (endPtr : p+n = stop) (ra : target r = dest) :
    windows img (Early.code writer ++ Console.code) ∗ sConf cpu (DFrac.own 1) c ∗
      clockCells cpu ∗ pcIs cpu writerPC ∗ T cpu ∗ (Early.State.mk r m).own cpu ∗
      trap cpu vec ∗ F ∗ (∀ w, resumeAt cpu (post c requestPC) dest
        iprop((Early.State.mk (sent (requestAt r p n x) stop w) m).own cpu ∗ trap cpu vec ∗ F))
        ⊢ wpLoop cpu :=
  nonemptyWith (fun _ c => Access.boot cpu c) hs hd sub hw hc hr args hp hn endPtr ra

end M0.Runtime.WriteStr
