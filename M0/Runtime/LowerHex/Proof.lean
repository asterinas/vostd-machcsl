import M0.Runtime.LowerHex.Steps

/-! Prove the whole digit loop for all RV64 inputs. The induction budget
is the number of remaining writable bytes. Each iteration divides the
input by sixteen, including the mandatory iteration for zero. -/
namespace M0.Runtime.LowerHex
open MachCSL M0.Early M0.Mapped Iris Iris.BI Iris.ProofMode
set_option maxHeartbeats 4200000
set_option maxRecDepth 16384

variable {l : Layout} {b : Buffer} {c : Code} {bank : RamBank} {m : Memory}
    {r : RegMap} {x : PAddr} {k : Nat}

private theorem loop (link : Linked l c) (h : Valid l b bank m)
    (v : Live l b r x k) (st : Bytes) (fuel : Nat)
    (room : k + fuel = 16) (pos : 0 < fuel) (small : x.toNat < 16 ^ fuel) :
    ∃ ds q path, Encoding x.toNat ds ∧ 0 < ds.length ∧ ds.length ≤ fuel ∧
      q.get 15 = BitVec.ofNat 64 (k + ds.length) ∧ Preserved r q ∧
      path ⊆ c.loop ∧ path.length = ds.length * c.loop.length ∧
      Early.run (l.entry+12) ⟨r,b.mem st m⟩ path bank =
        some (l.entry+34,⟨q,b.mem (deposit st (b.top-k) ds) m⟩) := by
  induction fuel generalizing k x r st with
  | zero => omega
  | succ n ih =>
    have step := iteration link h v (by omega) st
    obtain ⟨live,save⟩ := nextLive v
    have div : (x >>> 4).toNat = x.toNat / 16 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rw [show b.top-1-k = b.top-k-1 by omega] at step
    by_cases last : x >>> 4 = 0
    · rw [ite_eq_left last] at step
      have low : x.toNat < 16 := by rw [last] at div; simp at div; omega
      rw [Nat.mod_eq_of_lt low] at step
      exact ⟨[ascii x.toNat],_,c.loop,.last low,by simp,by simp,live.count,save,
        List.Subset.refl _,by simp,step⟩
    · rw [ite_eq_right last] at step
      have hi : x.toNat ≥ 16 := by
        apply Classical.byContradiction; intro bad
        exact last (BitVec.eq_of_toNat_eq (by rw [div,Nat.div_eq_of_lt (by omega)]; rfl))
      rw [Nat.pow_succ] at small
      have fit : (x >>> 4).toNat < 16^n := by rw [div]; omega
      have hn : 0 < n := by
        apply Classical.byContradiction; intro bad
        obtain rfl : n = 0 := by omega
        simp at small
        omega
      obtain ⟨ds,q,ys,digits,_,bound,count,preserve,sub,len,more⟩ :=
        ih live (write st (b.top-k-1) 1 (ascii (x.toNat % 16))) (by omega) hn fit
      rw [div] at digits
      rw [show b.top-(k+1) = b.top-k-1 by omega] at more
      refine ⟨ascii (x.toNat % 16) :: ds,q,c.loop ++ ys,.more hi digits,by simp,
        by simp [bound],?_,fun j hj => (preserve j hj).trans (save j hj),?_,?_,run_chain step more⟩
      · rw [count,List.length_cons,show k+1+ds.length = k+(ds.length+1) by omega]
      · intro y hy
        exact (List.mem_append.mp hy).elim id (fun m => sub m)
      · rw [List.length_append,len,List.length_cons,Nat.succ_mul,Nat.add_comm]

private def args (l : Layout) (b : Buffer) (r : RegMap) (len : PAddr) :=
  let q := ((r.set 14 (b.sp+24-len)).set 11 1).set 13 2
  ((q.set 12 l.prefixAddr).set 10 (r.get 16)).set 1 (l.entry+64)

private theorem call (link : Linked l c) (st : Bytes) (m : Memory) (r : RegMap)
    (sp : r.get 2 = b.sp) (bank : RamBank) :
    Early.run (l.entry+34) ⟨r,b.mem st m⟩ c.call bank =
      some (l.pad,⟨args l b r (r.get 15),b.mem st m⟩) := by
  apply Instruction.link link.call
  let p := l.entry
  let a := applyWord (· + ·) (r.get 2) 8
  let z := applyWord (· - ·) a (r.get 15)
  let s := ((r.set 10 a).set 10 z).set 14 (applyWord (· + ·) z 16)
  let t := (((s.set 10 (c.text.upper (p+42))).set 11 (applyWord (· + ·) 0 1)).set 13
    (applyWord (· + ·) 0 2)).set 12 (applyWord (· + ·) (c.text.upper (p+42)) (BitVec.signExtend 64 c.text.lo))
  let q := ((t.set 10 (applyWord (· + ·) 0 (r.get 16))).set 1 (c.callee.upper (p+56))).set 1 (p+64)
  simp (disch := decide) only [invoke,Instruction.execute,ite_eq_left,ite_eq_right,↓reduceIte,Act.run,
    Action.compute,computeSimple,Option.map_some,Option.bind_some]
  change some (withWord (c.callee.upper (p+56)) (fun a => jumpPc (a + BitVec.signExtend 64 c.callee.lo)),
    Early.State.mk q (b.mem st m)) = _
  rw [withWord_eq,← Ref.addr,link.callee]
  suffices eq : q = args l b r (r.get 15) by rw [eq]
  have sum : b.sp+8-r.get 15+16 = b.sp+24-r.get 15 := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm (-(r.get 15)),← BitVec.add_assoc,
      BitVec.add_assoc b.sp,BitVec.sub_eq_add_neg]
    rfl
  simp only [q,t,s,z,a,applyWord_eq,sp,sum]
  rw [← Ref.addr,link.text]
  funext i
  by_cases h1 : i = 1
  · subst i; rfl
  by_cases h10 : i = 10
  · subst i; exact BitVec.zero_add _
  simp only [args,RegMap.set,ite_eq_right h1,ite_eq_right h10]
  rfl

theorem run (link : Linked l c) (h : Valid l b bank m) (v : Input b r x) (st : Bytes) :
    ∃ q ds path, Output l b r x q ds ∧ path ⊆ c.sites ∧
      path.length = c.setup.length + (ds.length * c.loop.length + c.call.length) ∧
      Early.run l.entry ⟨r,b.mem st m⟩ path bank =
        some (l.pad,⟨q,b.mem (deposit st b.top ds) m⟩) := by
  obtain ⟨t,enter,live,h1⟩ := prepare (bank := bank) (m := m) link v st
  obtain ⟨ds,u,xs,digits,pos,bound,count,h2,sub,len,body⟩ :=
    loop link h live st 16 rfl (by decide) (by have := x.isLt; omega)
  rw [Nat.zero_add] at count
  have same : Preserved r u := fun j hj => (h2 j hj).trans (h1 j hj)
  have finish := call link (b := b) (deposit st b.top ds) m u
    ((same 2 (by decide)).trans v.stack) bank
  refine ⟨_,ds,c.setup ++ (xs ++ c.call),?_,?_,by simp [len],run_chain enter (run_chain body finish)⟩
  · refine ⟨digits,pos,bound,rfl,same 16 (by decide),rfl,rfl,rfl,?_,count,?_⟩
    · change b.sp+24-u.get 15 = _
      rw [count]
    intro j ne hj
    rw [← same j hj]
    have nz (k : BitVec 5) (lo : 10 ≤ k) (hi : k ≤ 15) : j ≠ k := by
      rintro rfl
      rcases hj with lt | gt
      · exact (Nat.not_lt_of_ge (show (10#5).toNat ≤ j.toNat from lo)) lt
      · exact (Nat.not_lt_of_ge (show j.toNat ≤ (15#5).toNat from hi)) gt
    simp only [args,RegMap.get,RegMap.set,ite_eq_right ne,
      ite_eq_right (nz 10 (by decide) (by decide)),ite_eq_right (nz 11 (by decide) (by decide)),
      ite_eq_right (nz 12 (by decide) (by decide)),ite_eq_right (nz 13 (by decide) (by decide)),
      ite_eq_right (nz 14 (by decide) (by decide))]
  · intro s hs
    simp only [Code.sites,List.mem_append] at hs ⊢
    exact hs.imp_right (fun a => a.imp_left (fun mem => sub mem))

theorem validWith [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg) (within : bank.Within machine.ram)
    {K : IProp GF} (access : Mapped.Access cpu cfg K) (link : Linked l c) (h : Valid l b bank m) (v : Input b r x) (st : Bytes) :
    (contract (GF := GF) cpu l b c.sites r x st m).Valid phys K cpu cfg := by
  obtain ⟨q,ds,xs,out,sub,_,proof⟩ := run link h v st
  have path := Early.run_pathWith within cpu cfg hc access _ _ _ _ _ proof
  have static := Replay.Program.embedTransition (ys := Early.code c.sites) path
    (fun _ mem => List.map_subset (fun i : Site => (i.pc,i.row)) sub mem)
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence static
  · iintro H; iexact H
  iintro H
  iexists q, ds
  iframe H
  ipureintro
  exact out

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg) (within : bank.Within machine.ram)
    (link : Linked l c) (h : Valid l b bank m) (v : Input b r x) (st : Bytes) :
    (contract (GF := GF) cpu l b c.sites r x st m).Valid phys (T cpu) cpu cfg :=
  validWith cpu hc within (Mapped.Access.boot cpu hc) link h v st

end M0.Runtime.LowerHex
