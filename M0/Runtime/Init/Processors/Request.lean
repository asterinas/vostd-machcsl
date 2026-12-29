import M0.Runtime.Early.EarlyDecode
import M0.Runtime.Early.EarlySequence
import M0.Code.InitImage

/-! The CPU count is a symbolic register input to the same linked OSTD
code. The one-hart branch skips the allocation. The other branch asks
the boot allocator for one pointer per secondary hart, rounded to pages. -/
namespace M0.Processors.Request
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def bytesFor (n : Nat) := ((8 * (n - 1) + 4095) / 4096) * 4096

theorem bounds {n : Nat} (lo : 1 < n) (hi : n ≤ 2^32) :
    0 < bytesFor n ∧ bytesFor n % 4096 = 0 ∧ bytesFor n ≤ 2^35 ∧
    8 * (n - 1) ≤ bytesFor n ∧ bytesFor n < 8 * (n - 1) + 4096 := by
  unfold bytesFor
  omega

theorem slots {n : Nat} (i j : Fin (n - 1)) (h : i < j) :
    8 * i.val + 8 ≤ 8 * j.val ∧ 8 * j.val + 8 ≤ bytesFor n := by
  unfold bytesFor
  omega

def startPC := rv_pc% KA.copyBsp [11]
def skipPC := rv_pc% KA.copyBsp [84]
def allocPC := KA.earlyAlloc

private def dec : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [11]), (rv_pc% KA.copyBsp [12])]
private def zero : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [12]), (rv_pc% KA.copyBsp [13])]
private def high : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [13]), (rv_pc% KA.copyBsp [14])]
private def overflow : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [14]), (rv_pc% KA.copyBsp [15])]
private def limit : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [15]), (rv_pc% KA.copyBsp [18])]
private def large : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [18]), (rv_pc% KA.copyBsp [19])]
private def align : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [19]), (rv_pc% KA.copyBsp [27])]
private def huge : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [27]), (rv_pc% KA.copyBsp [28])]
private def call : List Site := rv_sites% KA.initSnapshot [(rv_pc% KA.copyBsp [28]), (rv_pc% KA.copyBsp [33])]

def single := dec ++ zero
def multi := single ++ high ++ overflow ++ limit ++ large ++ align ++ huge ++ call
def rows := code multi

/-- Read cold error targets directly from the checked branch rows. -/
private def displacement (i : Site) : BitVec 13 :=
  match i.act with
  | .core (.simple (.branch _ _ _ k)) => k
  | _ => 0

def zeroOffset := displacement (zero.head (by decide))
def overflowOffset := displacement (overflow.head (by decide))
def largeOffset := displacement (large.head (by decide))
def hugeOffset := displacement (huge.head (by decide))

private def target (i : Site) := i.pc + BitVec.signExtend 64 (displacement i)

private theorem branch (s : State) (i : Site) (pc npc : Addr) (b : bop) (a d : Reg) (k : BitVec 13)
    (hp : pc = i.pc) (hn : i.row.npc i.pc = npc) (ha : i.act = .core (.simple (.branch b a d k)))
    (hv : a ≠ 0 ∧ (pc + BitVec.signExtend 64 k).toNat % 2 = 0) :
    Early.run pc s [i] = some
      ((if bcond b (s.regs.get a) (s.regs.get d) then pc + BitVec.signExtend 64 k else npc),s) := by
  subst pc
  rw [Early.run, ite_eq_left rfl, ha, hn]
  simp only [Act.run,Action.compute,computeSimple]
  rw [ite_eq_left hv,withWord_eq,withWord_eq]
  rfl

private def afterDec (s : State) := finish startPC s dec
private def afterHigh (s : State) := finish (rv_pc% KA.copyBsp [13]) (afterDec s) high
private def afterLimit (s : State) := finish (rv_pc% KA.copyBsp [15]) (afterHigh s) limit
private def afterAlign (s : State) := finish (rv_pc% KA.copyBsp [19]) (afterLimit s) align
def result (s : State) := finish (rv_pc% KA.copyBsp [28]) (afterAlign s) call

private theorem dec_run (s : State) :
    Early.run startPC s dec = some ((rv_pc% KA.copyBsp [12]),afterDec s) := by kernel_rfl

private theorem zero_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [12]) s zero =
      some ((if s.regs.get 8 == 0 then skipPC else (rv_pc% KA.copyBsp [13])),s) := by
  exact branch s (zero.head (by decide)) _ (rv_pc% KA.copyBsp [13]) .BEQ 8 0 zeroOffset
    rfl rfl rfl (by decide +kernel)

private theorem dec_reg (s : State) :
    (afterDec s).regs.get 8 = s.regs.get 10 + 0xffffffffffffffff := by
  rw [← applyWord_eq (· + ·)]
  kernel_rfl

private theorem high_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [13]) (afterDec s) high = some ((rv_pc% KA.copyBsp [14]),afterHigh s) := by kernel_rfl

private theorem overflow_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [14]) s overflow =
      some ((if s.regs.get 10 != 0 then target (overflow.head (by decide)) else (rv_pc% KA.copyBsp [15])),s) := by
  exact branch s (overflow.head (by decide)) _ (rv_pc% KA.copyBsp [15]) .BNE 10 0 overflowOffset
    rfl rfl rfl (by decide +kernel)

private theorem limit_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [15]) (afterHigh s) limit = some ((rv_pc% KA.copyBsp [18]),afterLimit s) := by kernel_rfl

private theorem large_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [18]) s large =
      some ((if !(s.regs.get 8).ult (s.regs.get 10) then target (large.head (by decide)) else (rv_pc% KA.copyBsp [19])),s) := by
  exact branch s (large.head (by decide)) _ (rv_pc% KA.copyBsp [19]) .BGEU 8 10 largeOffset
    rfl rfl rfl (by decide +kernel)

private theorem align_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [19]) (afterLimit s) align = some ((rv_pc% KA.copyBsp [27]),afterAlign s) := by kernel_rfl

private theorem huge_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [27]) s huge =
      some ((if !(s.regs.get 18).ult (s.regs.get 11) then target (huge.head (by decide)) else (rv_pc% KA.copyBsp [28])),s) := by
  exact branch s (huge.head (by decide)) _ (rv_pc% KA.copyBsp [28]) .BGEU 18 11 hugeOffset
    rfl rfl rfl (by decide +kernel)

private theorem call_run (s : State) :
    Early.run (rv_pc% KA.copyBsp [28]) (afterAlign s) call = some (allocPC,result s) := by kernel_rfl

private theorem high_reg (s : State) :
    (afterHigh s).regs.get 10 = (afterDec s).regs.get 8 >>> 61 := by
  exact Eq.trans (by kernel_rfl) (withWord_eq ((afterDec s).regs.get 8) (fun x => x >>> 61))

private theorem size_reg (s : State) :
    (finish (rv_pc% KA.copyBsp [19]) s align).regs.get 18 =
      ((s.regs.get 8 <<< 3) + 0x7ff#64 + 0x7f9#64) &&& 0xfffffffffffff000#64 := by
  have h : (finish (rv_pc% KA.copyBsp [19]) s align).regs.get 18 = applyWord (· &&& ·)
      (applyWord (· + ·) (applyWord (· + ·)
        (withWord (s.regs.get 8) (fun x => x <<< 3)) 0x7ff#64) 0x7f9#64)
      0xfffffffffffff000#64 := by kernel_rfl
  simpa only [applyWord_eq,withWord_eq] using h

private theorem size_arg (s : State) :
    (finish (rv_pc% KA.copyBsp [28]) s call).regs.get 11 = s.regs.get 18 := by
  have h : (finish (rv_pc% KA.copyBsp [28]) s call).regs.get 11 = applyWord (· + ·) 0#64 (s.regs.get 18) := by kernel_rfl
  simpa only [applyWord_eq, BitVec.zero_add] using h

private theorem rounded (x : Addr) : x &&& 0xfffffffffffff000#64 = (x >>> 12) <<< 12 := by
  exact (BitVec.shiftLeft_ushiftRight (x := x) (n := 12)).symm

private theorem size_nat (x : Addr) {n : Nat} (hn : x.toNat = n - 1) (hi : n ≤ 2^32) :
    ((((x <<< 3) + 0x7ff#64 + 0x7f9#64) &&& 0xfffffffffffff000#64)).toNat = bytesFor n := by
  rw [rounded]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, bytesFor]
  omega

private theorem remaining (s : State) {n : Nat} (h : (s.regs.get 10).toNat = n)
    (lo : 0 < n) : ((afterDec s).regs.get 8).toNat = n - 1 := by
  rw [dec_reg, BitVec.toNat_add, h]
  have hx := (s.regs.get 10).isLt
  change (s.regs.get 10).toNat < 2^64 at hx
  change (n + 18446744073709551615) % 2^64 = n - 1
  omega

private theorem limit_reg (s : State) :
    (afterLimit s).regs.get 8 = (afterDec s).regs.get 8 ∧
      ((afterLimit s).regs.get 10).toNat = 2^61 - 511 ∧
      ((afterAlign s).regs.get 11).toNat = 2^63 - 4095 := by
  have a (t : State) : (finish (rv_pc% KA.copyBsp [13]) t high).regs.get 8 = t.regs.get 8 := by kernel_rfl
  have b (t : State) : (finish (rv_pc% KA.copyBsp [15]) t limit).regs.get 8 = t.regs.get 8 := by kernel_rfl
  have c (t : State) : ((finish (rv_pc% KA.copyBsp [15]) t limit).regs.get 10).toNat = 2^61 - 511 := by kernel_rfl
  have d (t : State) : ((finish (rv_pc% KA.copyBsp [19]) t align).regs.get 11).toNat = 2^63 - 4095 := by kernel_rfl
  exact ⟨(b (afterHigh s)).trans (a (afterDec s)), c (afterHigh s), d (afterLimit s)⟩

private theorem size_eq (s : State) {n : Nat}
    (h : (s.regs.get 10).toNat = n) (lo : 1 < n) (hi : n ≤ 2^32) :
    ((afterAlign s).regs.get 18).toNat = bytesFor n := by
  unfold afterAlign
  rw [size_reg, (limit_reg s).1]
  exact size_nat _ (remaining _ h (by omega)) hi

theorem single_run (s : State) (h : (s.regs.get 10).toNat = 1) :
    Early.run startPC s single = some (skipPC, afterDec s) := by
  have hz : (afterDec s).regs.get 8 = 0 :=
    BitVec.eq_of_toNat_eq (remaining s h (by decide))
  rw [single, run_append, dec_run, Option.bind_some, zero_run, hz]
  rfl

private theorem seq {pc mid pf : Addr} {s t u : State} {xs ys : List Site}
    (a : Early.run pc s xs = some (mid,t)) (b : Early.run mid t ys = some (pf,u)) :
    Early.run pc s (xs ++ ys) = some (pf,u) := by
  rw [run_append,a,Option.bind_some]
  exact b

theorem multi_run (s : State) {n : Nat} (h : (s.regs.get 10).toNat = n)
    (lo : 1 < n) (hi : n ≤ 2^32) :
    Early.run startPC s multi = some (allocPC,result s) := by
  have hr := remaining s h (by omega)
  have hnz : ((afterDec s).regs.get 8 == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    rw [he] at hr
    change 0 = n - 1 at hr
    omega
  have hz : (afterHigh s).regs.get 10 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [high_reg, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr]
    exact Nat.div_eq_of_lt (by omega)
  have hl : ((afterLimit s).regs.get 8).ult ((afterLimit s).regs.get 10) = true := by
    rw [BitVec.ult_iff_toNat_lt, (limit_reg s).1, hr, (limit_reg s).2.1]
    omega
  have ha : ((afterAlign s).regs.get 18).ult ((afterAlign s).regs.get 11) = true := by
    rw [BitVec.ult_iff_toNat_lt, size_eq _ h lo hi, (limit_reg s).2.2]
    exact Nat.lt_of_le_of_lt (bounds lo hi).2.2.1 (by decide)
  have a := zero_run (afterDec s)
  rw [hnz, ite_eq_right (by decide)] at a
  have b := overflow_run (afterHigh s)
  rw [hz, ite_eq_right (by decide)] at b
  have c := large_run (afterLimit s)
  rw [hl, ite_eq_right (by decide)] at c
  have d := huge_run (afterAlign s)
  rw [ha, ite_eq_right (by decide)] at d
  exact seq (seq (seq (seq (seq (seq (seq (seq (dec_run s) a) (high_run s)) b)
    (limit_run s)) c) (align_run s)) d) (call_run s)

private def stable (t s : State) := t.mem = s.mem ∧ t.regs.get 2 = s.regs.get 2 ∧
  t.regs.get 3 = s.regs.get 3

private theorem stable.trans {s t u : State} (a : stable s t) (b : stable t u) : stable s u :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.trans b.2.2⟩

theorem post (s : State) {n : Nat} (h : (s.regs.get 10).toNat = n)
    (lo : 1 < n) (hi : n ≤ 2^32) :
    (result s).mem = s.mem ∧ (result s).regs.get 1 = (rv_pc% KA.copyBsp [33]) ∧
    (result s).regs.get 2 = s.regs.get 2 ∧ (result s).regs.get 3 = s.regs.get 3 ∧
    (result s).regs.get 10 = 4096 ∧ ((result s).regs.get 11).toNat = bytesFor n := by
  have a (t : State) : stable (afterDec t) t := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have b (t : State) : stable (finish (rv_pc% KA.copyBsp [13]) t high) t := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have c (t : State) : stable (finish (rv_pc% KA.copyBsp [15]) t limit) t := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have d (t : State) : stable (finish (rv_pc% KA.copyBsp [19]) t align) t := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have e (t : State) : stable (finish (rv_pc% KA.copyBsp [28]) t call) t := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  have ra (t : State) : (finish (rv_pc% KA.copyBsp [28]) t call).regs.get 1 = (rv_pc% KA.copyBsp [33]) := by kernel_rfl
  have arg (t : State) : (finish (rv_pc% KA.copyBsp [28]) t call).regs.get 10 = 4096 := by kernel_rfl
  have eq : stable (result s) s := (e (afterAlign s)).trans ((d (afterLimit s)).trans
    ((c (afterHigh s)).trans ((b (afterDec s)).trans (a s))))
  refine ⟨eq.1,ra (afterAlign s),eq.2.1,eq.2.2,arg (afterAlign s),?_⟩
  unfold result
  rw [size_arg, size_eq _ h lo hi]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem execute (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (s : State) {n : Nat} (h : (s.regs.get 10).toNat = n) (lo : 1 < n) (hi : n ≤ 2^32) :
    path (GF := GF) cpu c startPC (s.own cpu) rows allocPC ((result s).own cpu) :=
  Early.run_path cpu c hc _ _ _ _ _ (multi_run s h lo hi)

end M0.Processors.Request
