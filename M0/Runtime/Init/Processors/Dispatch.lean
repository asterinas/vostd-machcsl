import M0.Runtime.Init.Processors.Request
import M0.Runtime.Init.Processors.Bsp
import M0.Runtime.Count

/-! Connect the runtime count to the compiled caller. This boundary
assumes that the preceding CPU enumeration returned Some(count).
In particular it is independent of the number of harts in the fixture. -/
namespace M0.Processors.Dispatch
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early
open KernelInit

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def enter : List Site := rv_sites% KA.initSnapshot
  [(rv_pc% KA.ostdInit [32]), (rv_pc% KA.ostdInit [35]),
   (rv_pc% KA.ostdInit [36]), (rv_pc% KA.ostdInit [40]),
   KA.copyBsp, (rv_pc% KA.copyBsp [11])]

def rows := code enter ++ Request.rows

def saved (r : RegMap) (xs : Bytes) :=
  finish Bsp.startPC ⟨(r.set 2 linked.second).set 10 1,work xs []⟩ enter

theorem prepare (r : RegMap) (xs : Bytes) (hs : r.get 2 = linked.second)
    (ht : r.get 10 = 1) :
    Early.run Bsp.startPC ⟨r,work xs []⟩ enter = some (Request.startPC,saved r xs) := by
  have he : Early.run Bsp.startPC ⟨(r.set 2 linked.second).set 10 1,work xs []⟩ enter =
      some (Request.startPC,saved r xs) := by kernel_rfl
  rw [set_known r _ _ hs, set_known r _ _ ht] at he
  exact he

private theorem truncate (x : Addr) (h : x.toNat < 2^32) :
    ((x <<< 32) >>> 32).toNat = x.toNat := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem argument (r : RegMap) (xs : Bytes) {n : Nat} (hn : (r.get 11).toNat = n)
    (hi : n < 2^32) : ((saved r xs).regs.get 10).toNat = n := by
  have he : (saved r xs).regs.get 10 = withWord
      (withWord (applyWord (· + ·) 0#64 (r.get 11)) (fun x => x <<< 32)) (fun x => x >>> 32) :=
    by kernel_rfl
  simp only [withWord_eq,applyWord_eq,BitVec.zero_add] at he
  rw [he,truncate _ (hn ▸ hi),hn]

theorem stack (r : RegMap) (xs : Bytes) :
    (saved r xs).regs.get 2 = linked.second - 0x50 ∧
    (saved r xs).regs.get 3 = r.get 3 := ⟨by kernel_rfl,by kernel_rfl⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}

theorem multi (i : Runtime.Input m dt pa fw) (lo : 1 < i.config.harts)
    (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs : Bytes) (hs : r.get 2 = linked.second)
    (ht : r.get 10 = 1) (hn : (r.get 11).toNat = i.config.harts) :
    let t := Request.result (saved r xs)
    path (GF := GF) cpu c Bsp.startPC (State.own cpu ⟨r,work xs []⟩) rows Request.allocPC (t.own cpu) ∧
    t.regs.get 2 = linked.second - 0x50 ∧ t.regs.get 3 = r.get 3 ∧
    t.regs.get 1 = (rv_pc% KA.copyBsp [33]) ∧ t.regs.get 10 = 4096 ∧
    (t.regs.get 11).toNat = Request.bytesFor i.config.harts := by
  have h := argument r xs hn i.count.2
  have hp := Early.run_path cpu c hc _ _ _ _ _ (prepare r xs hs ht)
  obtain ⟨_,hra,hsp,hgp,ha,hb⟩ := Request.post _ h lo (Nat.le_of_lt i.count.2)
  exact ⟨hp.append (Request.execute cpu hc _ h lo (Nat.le_of_lt i.count.2)),hsp.trans (stack r xs).1,
    hgp.trans (stack r xs).2,hra,ha,hb⟩

theorem single (i : Runtime.Input m dt pa fw) (one : i.config.harts = 1)
    (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs : Bytes) (hs : r.get 2 = linked.second)
    (ht : r.get 10 = 1) (hn : (r.get 11).toNat = i.config.harts)
    (P : Addr → Bool) (hp : P (r.get 3) = true) :
    path (GF := GF) cpu c Bsp.startPC (State.own cpu ⟨r,work xs []⟩)
      Bsp.rows Bsp.retPC (stopped cpu [] (withReg 3 P Bsp.check)) :=
  Bsp.execute cpu hc r xs hs ht (BitVec.eq_of_toNat_eq (hn.trans one)) P hp

end M0.Processors.Dispatch
