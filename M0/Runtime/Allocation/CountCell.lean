import M0.Runtime.Allocation.CountReg

/-! All four bytes must be readable, even when the hart ID is never
used after conversion. The exact register computation takes place in
the suffix of b435. -/

namespace M0.Runtime.Allocation.Processors.Cell
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def after (bank : RamBank) (r : RegMap) (m : Memory) :=
  ((suffixRun b435 4 bank (readPC+16,⟨r,m⟩)).getD (0,⟨r,m⟩)).2.regs

variable {b : BootConfig} {r : RegMap} {m : Memory} {i : Nat} {a : PAddr}

private theorem finish (h : Live r i) (bank : RamBank) (m : Memory) (link : r.get 1 = ret) :
    suffixRun b435 4 bank (readPC+16,⟨r,m⟩) = some (ret,⟨after bank r m,m⟩) ∧
      Live (after bank r m) i ∧ (after bank r m).get 10 = 1 := by
  have eq : suffixRun b435 4 bank (readPC+16,⟨r.set 1 ret,m⟩) =
      some (ret,⟨after bank (r.set 1 ret) m,m⟩) := by kernel_rfl
  rw [set_known _ _ _ link] at eq
  exact ⟨eq,⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩,rfl⟩

theorem read (h : Live r i) (data : Data b m a) (link : r.get 1 = ret) (arg : r.get 10 = a) :
    ∃ q, program.step b.ram readPC ⟨r,m⟩ = some (ret,⟨q,m⟩) ∧ Live q i ∧ q.get 10 = 1 := by
  obtain ⟨x,hx⟩ := data.zero
  obtain ⟨y,hy⟩ := data.one
  obtain ⟨z,hz⟩ := data.two
  obtain ⟨d,hd⟩ := data.three
  let s := r.set 11 (Load.lbu.extend y)
  let t := s.set 12 (Load.lbu.extend z)
  let u := t.set 13 (Load.lbu.extend x)
  let v := u.set 10 (Load.lb.extend d)
  have eq : program.step b.ram readPC ⟨r,m⟩ =
      (Act.run readPC (readPC+4) ⟨r,m⟩
        (.load .lbu 11 10 1) b.ram).bind (suffixRun b435 1 b.ram) := by kernel_rfl
  have one : suffixRun b435 1 b.ram (readPC+4,⟨s,m⟩) =
      (Act.run (readPC+4) (readPC+8) ⟨s,m⟩
        (.load .lbu 12 10 2) b.ram).bind (suffixRun b435 2 b.ram) := by kernel_rfl
  have two : suffixRun b435 2 b.ram (readPC+8,⟨t,m⟩) =
      (Act.run (readPC+8) (readPC+12) ⟨t,m⟩
        (.load .lbu 13 10 0) b.ram).bind (suffixRun b435 3 b.ram) := by kernel_rfl
  have three : suffixRun b435 3 b.ram (readPC+12,⟨u,m⟩) =
      (Act.run (readPC+12) (readPC+16) ⟨u,m⟩
        (.load .lb 10 10 3) b.ram).bind (suffixRun b435 4 b.ram) := by kernel_rfl
  have live : Live v i :=
    ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  obtain ⟨run,post⟩ := finish live b.ram m link
  refine ⟨_,?_,post⟩
  have sa : s.get 10 = a := arg
  have ta : t.get 10 = a := arg
  have ua : u.get 10 = a := arg
  rw [eq,load (op := .lbu) (r := r) (d := 11) (rs := 10) (k := 1)
    (by rw [arg]; rfl) rfl hy.legal hy.read (by decide),Option.bind_some]
  change suffixRun b435 1 b.ram (readPC+4,⟨s,m⟩) = _
  rw [one,load (op := .lbu) (r := s) (d := 12) (rs := 10) (k := 2)
    (by rw [sa]; rfl) rfl hz.legal hz.read (by decide),Option.bind_some]
  change suffixRun b435 2 b.ram (readPC+8,⟨t,m⟩) = _
  rw [two,load (op := .lbu) (r := t) (d := 13) (rs := 10) (k := 0)
    (by rw [ta]; exact BitVec.add_zero _) rfl hx.legal hx.read (by decide),Option.bind_some]
  change suffixRun b435 3 b.ram (readPC+12,⟨u,m⟩) = _
  rw [three,load (op := .lb) (r := u) (d := 10) (rs := 10) (k := 3)
    (by rw [ua]; rfl) rfl hd.legal hd.read (by decide),Option.bind_some]
  exact run

theorem accept (h : Live r i) (bank : RamBank) (m : Memory) (ok : r.get 10 = 1) :
    ∃ q, program.run bank ret ⟨r,m⟩ 3 = some (KA.fdtChild,⟨q,m⟩) ∧
      Live q (i+1) ∧ q.get 1 = backPC ∧ q.get 10 = sp+0xe0 ∧ q.get 11 = Buffer.dst := by
  have eq : program.step bank ret ⟨r.set 10 1,m⟩ =
      some (tallyPC,⟨(r.set 10 1).set 11 1,m⟩) := by kernel_rfl
  rw [set_known _ _ _ ok] at eq
  have live : Live (r.set 11 1) i :=
    ⟨h.stack,h.gp,h.count,h.cpu,h.type,h.fromPtr,h.toPtr,h.threshold,h.marker,h.three⟩
  obtain ⟨run,post⟩ := accepted live bank m
  exact ⟨_,first eq run,post,rfl,rfl,rfl⟩

theorem run {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (data : Data b m a) :
    ∃ q, program.run b.ram startPC ⟨r,m⟩ 8 = some (KA.fdtChild,⟨q,m⟩) ∧
      Live q (i+1) ∧ q.get 1 = backPC ∧ q.get 10 = sp+0xe0 ∧ q.get 11 = Buffer.dst := by
  obtain ⟨s,one,h₁,link,arg⟩ := call p h data
  obtain ⟨two,h₂⟩ := size p h₁ data arg
  obtain ⟨u,three,h₃,ok⟩ := read h₂ data link rfl
  obtain ⟨q,four,post⟩ := accept h₃ b.ram m ok
  exact ⟨q,transfer one (transfer two (first three four)),post⟩

end M0.Runtime.Allocation.Processors.Cell
