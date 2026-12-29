import M0.Runtime.Geometry.Selection.Link
import M0.Runtime.Geometry.Rows
import M0.Memory.FrameMeta.Extrema.Setup

/-! Enter the allocator loop from the lock result. The compiler computes
the end pointer by unsigned multiply-high and shifts on the record count. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Conditions M0.Allocator.Sites
open M0.FrameMeta.Extrema (Row Rows limit cursor)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def readyMem (m rest : Memory) : Prop :=
  match m with
  | a :: f :: d :: tail =>
    if checkWord a.base (phys Allocator.sp) && a.len == 0xa0 &&
       checkWord f.base Allocator.lockPA && f.len == 4 &&
       checkWord d.base (Allocator.lockPA + 8) && d.len == 56 &&
       checkWord (read a.bytes 0x98 8) Allocator.retPC &&
       (List.range 4).all (fun i => f.bytes i == Publish.bytes 1 i)
    then tail = rest else False
  | _ => False

def setupRegs (r : RegMap) :=
  (((r.set 2 Allocator.sp).set 8 KA.allocator).set 10 1).set 11 0

def lockedMem (xs d vs : Bytes) : Memory :=
  ⟨phys Allocator.sp,0xa0,xs⟩ :: ⟨Allocator.lockPA,4,write (Publish.bytes 0) 0 4 1⟩ ::
    ⟨Allocator.lockPA + 8,56,d⟩ :: Allocator.tableMem vs


def before := allocatorInit_at10 ++ allocatorInit_at12 ++ allocatorInit_at17 ++ allocatorInit_at25.take 6
def checks := allocatorInit_at25.drop 6 ++ allocatorInit_at32
def boundPC := rv_pc% KA.allocatorInit [31]
def formPC := rv_pc% KA.allocatorInit [33]
def pre := before ++ (checks ++ allocatorInit_at33)

private def readyCount (r : RegMap) (n : Addr) :=
  r.get 2 = Allocator.sp ∧ r.get 8 = KA.allocator ∧ r.get 10 = 513 ∧
  r.get 11 = n ∧ r.get 17 = KA.earlyInfo

def entryState (r : RegMap) (xs d table : Bytes) :=
  Early.State.mk (setupRegs r) (lockedMem (write xs 0x98 8 Allocator.retPC) d table)

private theorem beginScan (r : RegMap) (xs d vs : Bytes) (rs : List Region) :
    let t := Allocator.seedFor rs vs
    ∃ u, Early.run Allocator.checkPC (entryState r xs d t) before = some (boundPC,u) ∧
      readyCount u.regs (BitVec.ofNat 64 rs.length) ∧ readyMem u.mem (Allocator.tableMem t) := by
  let t := Allocator.seedFor rs vs
  let n := BitVec.ofNat 64 rs.length
  have eq : obligations (fun _ => false) boundPC
      (fun u => readyCount u.regs n ∧ readyMem u.mem (Allocator.tableMem t))
      Allocator.checkPC (entryState r xs d t) before =
    ((Allocator.sp = Allocator.sp ∧ KA.allocator = KA.allocator ∧ (513:Addr) = 513 ∧
      pack n = n ∧ KA.earlyInfo = KA.earlyInfo) ∧
      Allocator.tableMem t = Allocator.tableMem t) := by unfold t n; kernel_rfl
  refine sound (pick := fun _ => false)
    (post := fun u => readyCount u.regs n ∧ readyMem u.mem (Allocator.tableMem t)) ?_
  rw [eq]
  exact ⟨⟨rfl,rfl,rfl,pack_eq _,rfl⟩,rfl⟩

private theorem guards {r : RegMap} {n : Nat} (m : Memory)
    (init : readyCount r (BitVec.ofNat 64 n)) (pos : 0 < n) (fits : n ≤ 512) :
    Early.run boundPC ⟨r,m⟩ checks = some (formPC,⟨r,m⟩) := by
  have a := init.2.2.1
  have k := init.2.2.2.1
  have ok : bcond .BGEU (r.get 11) (r.get 10) = false := by
    rw [a,k,bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change n < 513
    omega
  have ne : bcond .BEQ (r.get 11) (r.get 0) = false := by
    rw [k,bcond,Bool.eq_false_iff,ne_eq,beq_iff_eq,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact Nat.ne_of_gt pos
  unfold checks
  exact run_chain (FrameMeta.Extrema.branch (i := allocatorInit_at25[6]) .BGEU 11 10 0x1d6
    (rv_pc% KA.allocatorInit [197]) (rv_pc% KA.allocatorInit [32]) false ok)
    (FrameMeta.Extrema.branch (i := allocatorInit_at32[0]) (pc := (rv_pc% KA.allocatorInit [32])) .BEQ 11 0 0xd8
      (rv_pc% KA.allocatorInit [107]) formPC false ne)

private def plus := applyWord (· + ·)
private def quotient (n : Addr) :=
  LeanRV64D.Functions.mult_to_bits_half .Unsigned .Unsigned
    (plus (FrameMeta.Extrema.widen .low n) (-24)) 0xaaaaaaaaaaaaaaab .High
private def upperPtr (v base : Addr) :=
  plus (plus (withWord (withWord v (· >>> 4)) (· <<< 3))
    (plus (applyWord (· &&& ·) v (-16)) base)) 0x60

private theorem limitCheck : ∀ i : Fin 512,
    upperPtr (quotient (BitVec.ofNat 64 (i.val+1))) KA.earlyInfo = cursor (i.val+1) := by
  decide +kernel

private def made (r : RegMap) :=
  ((Early.run formPC ⟨r,[]⟩ allocatorInit_at33).getD (0,⟨r,[]⟩)).2.regs

private theorem initRun (r : RegMap) (m : Memory) :
    Early.run formPC ⟨r,m⟩ allocatorInit_at33 = some (loopPC,⟨made r,m⟩) := by kernel_rfl

private def partialRegs (r : RegMap) :=
  ((Early.run formPC ⟨r,[]⟩ (allocatorInit_at33.take 17)).getD (0,⟨r,[]⟩)).2.regs

private def lastRegs (r : RegMap) :=
  ((Early.run (rv_pc% KA.allocatorInit [50]) ⟨r,[]⟩ (allocatorInit_at33.drop 17)).getD (0,⟨r,[]⟩)).2.regs

private theorem partialLen (r : RegMap) :
    (partialRegs r).get 11 = quotient (r.get 11) := by kernel_rfl

private theorem tailPtr (r : RegMap) :
    (lastRegs r).get 17 = upperPtr (r.get 11) (r.get 17) := by kernel_rfl

private theorem results (r : RegMap) :
    Live (made r) (plus (r.get 17) 0x48)
      (upperPtr (quotient (r.get 11)) (r.get 17)) vacant := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_4 =>
    rw [show made r = lastRegs (partialRegs r) by kernel_rfl,tailPtr,partialLen]
    kernel_rfl
  all_goals kernel_rfl

private theorem placed {m : Memory} {vs : Bytes} (ok : readyMem m (Allocator.tableMem vs)) :
    Scan.TableAt vs m := by
  unfold readyMem at ok
  split at ok
  case h_2 => contradiction
  rename_i a f d tail
  split at ok
  case isFalse => contradiction
  rename_i h
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hn⟩,hf⟩,hk⟩,hd⟩,hz⟩,_⟩,_⟩ := h
  rw [ok]
  cases a
  cases f
  cases d
  dsimp only at ha hn hf hk hd hz
  subst_vars
  exact Scan.TableAt.push (by decide +kernel) (Scan.TableAt.push (by decide +kernel)
    (Scan.TableAt.push (by decide +kernel) (Scan.TableAt.head (by decide +kernel))))

private theorem prepare {r : RegMap} {rs : List Region}
    (ready : readyCount r (BitVec.ofNat 64 rs.length))
    (ne : rs ≠ []) (fits : rs.length ≤ 512) :
    Live (made r) (cursor 0) (limit (cursor 0) rs) vacant := by
  have h := results r
  rw [ready.2.2.2.1,ready.2.2.2.2] at h
  have len := List.length_pos_iff.mpr ne
  have ptr := limitCheck ⟨rs.length-1,by omega⟩
  dsimp only at ptr
  rw [Nat.sub_add_cancel len] at ptr
  rw [ptr] at h
  change Live (made r) (cursor 0) (cursor rs.length) vacant at h
  exact h

/-- Starting with the acquired lock and any nonempty table that fits the
published array, use the actual length load and both guards to enter the
scan. The table remains available after the stack stores. -/
theorem scanTable {rs : List Region} (ok : ∀ y ∈ rs, SoundRow y)
    (ne : rs ≠ []) (fits : rs.length ≤ 512) (r : RegMap) (xs d vs : Bytes) :
    let t := Allocator.seedFor rs vs
    ∃ q m, Early.run Allocator.checkPC (entryState r xs d t) (pre ++ trace vacant rs) =
        some (splitPC,⟨q,m⟩) ∧ q.get 2 = Allocator.sp ∧ q.get 8 = KA.allocator ∧
      Live q (limit (cursor 0) rs) (limit (cursor 0) rs) (vacant.select rs) ∧
      readyMem m (Allocator.tableMem t) := by
  obtain ⟨⟨u,m⟩,first,rd,held⟩ := beginScan r xs d vs rs
  change readyCount u _ at rd
  have check := guards m rd (List.length_pos_iff.mpr ne) fits
  have init := initRun u m
  have live := prepare rd ne fits
  have room : (cursor 0).toNat + 24 * rs.length < 2^64 := by
    have : (cursor 0).toNat + 24 * 512 < 2^64 := by decide +kernel
    omega
  have table := (placed held).rows fits
  obtain ⟨q,exec,win⟩ := execute ok ne room table live ⟨Nat.le_refl _,Nat.le_refl _⟩
  have reg := saved exec
  have sp : (made u).get 2 = u.get 2 := Early.run_preserves (k := 2) (by decide +kernel) init
  have addr : (made u).get 8 = u.get 8 := Early.run_preserves (k := 8) (by decide +kernel) init
  exact ⟨q,m,run_chain (run_chain first (run_chain check init)) exec,
    reg.1.trans (sp.trans rd.1),reg.2.2.trans (addr.trans rd.2.1),win,held⟩

end M0.Runtime.Geometry.Selection
