import M0.Runtime.Geometry.Aligned
import M0.Runtime.Allocation.Instructions
import Batteries.Tactic.OpenPrivate

/-! Execution of the real allocator call, including the AMO and the
release store, on a bank with an arbitrary initial stack and payload. -/

namespace M0.Runtime.Geometry.Selection
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open private pick splitPC ready choices justified prepend release from M0.Runtime.Geometry.Selection

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

def stackPA := phys Allocator.sp
def body (d vs : Bytes) : Memory :=
  ⟨Allocator.lockPA,4,Publish.bytes 0⟩ ::
  ⟨Allocator.lockPA + 8,56,d⟩ :: Allocator.tableMem vs

def work (xs d vs : Bytes) : Memory := ⟨stackPA,0xa0,xs⟩ :: body d vs

def call : List Site :=
  rv_sites% KA.initSnapshot [KA.ostdInit + 0x12,KA.ostdInit + 0x1a] ++
  rv_sites% KA.initSnapshot [KA.allocatorInit,KA.allocatorInit + 0x16]

theorem callSites : program.flatten [Allocator.callPC,KA.allocatorInit] = some call := by kernel_rfl

private def holding (d vs : Bytes) (s : Early.State) : Prop :=
  match s.mem with
  | a :: rest =>
    if checkWord (s.regs.get 2) Allocator.sp && checkWord (s.regs.get 8) KA.allocator &&
       checkWord (s.regs.get 10) 1 && checkWord a.base stackPA && a.len == 0xa0 &&
       checkWord (read a.bytes 0x98 8) Allocator.retPC
    then rest = body d vs else False
  | [] => False

private theorem prologue (r : RegMap) (xs d vs : Bytes) :
    Conditions.obligations (fun _ => false) Allocator.lockPC (holding d vs)
      Allocator.callPC ⟨r.set 2 KernelInit.linked.second,work xs d vs⟩ call =
      (body d vs = body d vs) := by kernel_rfl

private def setRegs (r : RegMap) :=
  (((r.set 2 Allocator.sp).set 8 KA.allocator).set 10 1).set 11 0

def held (xs d vs : Bytes) := Allocation.put Allocator.lockPA 4 1 (work xs d vs)

private theorem checkHeld (l : RegionLayout) (r : RegMap) (xs d vs : Bytes) :
    let table := Allocator.seedFor l.regions vs
    Conditions.obligations pick splitPC
      (fun t => ready t table l.main.start (BitVec.ofNat 64 l.dtbStart)) Allocator.checkPC
       ⟨setRegs r, held (write xs 0x98 8 Allocator.retPC) d table⟩
         (Allocator.program.take 127) =
      choices l (Allocator.tableMem table) := by dsimp only; kernel_rfl

private theorem executeHeld {l : RegionLayout} (v : l.Valid) (prefer : Prefer l)
    (top : l.ram.limit < 2^32) (r : RegMap) (xs d vs : Bytes)
    (hr : r.get 2 = Allocator.sp) (ha : r.get 8 = KA.allocator) (hv : r.get 10 = 1)
    (ret : read xs 0x98 8 = Allocator.retPC) (enc : encodes (slice vs 0x38) l.regions) :
    ∃ t, Early.run Allocator.checkPC ⟨r.set 11 0,held xs d vs⟩ Allocator.program =
      some (Allocator.retPC,t) ∧ Allocator.inspect l t = some (Allocator.tableMem vs) := by
  have e := checkHeld l r xs d vs
  rw [setRegs,set_known r _ _ hr,set_known r _ _ ha,set_known r _ _ hv,
    Regions.Dram.unchanged _ ret,Allocator.seedFor_eq _ _ enc] at e
  obtain ⟨t,run,outputs⟩ := Conditions.sound (Eq.mpr e (justified v prefer top _))
  have h := prepend run (release l t _ outputs)
  rw [List.take_append_drop, Early.observe] at h
  split at h
  case h_2 => contradiction
  rename_i pc u exec
  split at h
  case isFalse => contradiction
  rename_i good
  obtain rfl := (checkWord_eq _ _).mp good
  exact ⟨u,exec,h⟩

def footprint := (work (fun _ => 0) (fun _ => 0) (fun _ => 0)).map View.area

private theorem inside : ∀ p ∈ footprint, imageStart ≤ p.start ∧ p.start + p.len ≤ imageEnd := by
  have h : footprint.all (fun p => decide (imageStart ≤ p.start ∧ p.start + p.len ≤ imageEnd)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem backing {l : RegionLayout} {m : Memory} (v : l.Valid)
    (lo : l.kernelStart = imageStart) (hi : l.kernelEnd = imageEnd)
    (shape : m.map View.area = footprint) : View.backed l.ram m := by
  intro p hp
  rw [shape] at hp
  obtain ⟨a,b⟩ := inside p hp
  rw [← lo] at a
  rw [← hi] at b
  exact ⟨Nat.le_trans (Nat.le_of_lt v.before) a,
    Nat.le_trans b (Nat.le_of_lt (Nat.lt_trans v.gap (Nat.lt_trans v.blob v.after)))⟩

private theorem claim (xs d vs : Bytes) :
    Early.access Allocator.lockPA 4 (some 1) (work xs d vs) = some (0,held xs d vs) :=
  Allocation.write_ok (x := 0) (by unfold Report.Word; kernel_rfl) 1

private theorem atomic {r : RegMap} (hr : r.get 8 = KA.allocator) (hv : r.get 10 = 1)
    {m t : Memory} (bank : RamBank) (ok : Early.access Allocator.lockPA 4 (some 1) m = some (0,t)) :
    program.step bank Allocator.lockPC ⟨r,m⟩ =
      some (Allocator.checkPC, ⟨r.set 11 0,t⟩) := by
  have eq :
      program.step bank Allocator.lockPC ⟨(r.set 8 KA.allocator).set 10 1,m⟩ =
        (Early.access Allocator.lockPA 4 (some 1) m).bind fun q =>
          if q.1 == 0 then some (Allocator.checkPC,
            ⟨((r.set 8 KA.allocator).set 10 1).set 11 0,q.2⟩) else none := by kernel_rfl
  rw [set_known r _ _ hr,set_known r _ _ hv,ok] at eq
  exact eq

private theorem callRaw (r : RegMap) (xs d vs : Bytes) (sp : r.get 2 = KernelInit.linked.second) :
    ∃ q ys, Early.run Allocator.callPC ⟨r,work xs d vs⟩ call =
      some (Allocator.lockPC,⟨q,work ys d vs⟩) ∧
    q.get 2 = Allocator.sp ∧ q.get 8 = KA.allocator ∧ q.get 10 = 1 ∧
    read ys 0x98 8 = Allocator.retPC := by
  have e := prologue r xs d vs
  rw [set_known r _ _ sp] at e
  obtain ⟨⟨q,m⟩,run,post⟩ := Conditions.sound (Eq.mpr e rfl)
  match m with
  | ⟨a,n,ys⟩ :: rest =>
    simp only [holding] at post
    split at post
    case isFalse => contradiction
    rename_i ok
    simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨sp',ha⟩,hv⟩,rfl⟩,rfl⟩,ret⟩ := ok
    subst rest
    exact ⟨q,ys,run,sp',ha,hv,ret⟩
  | [] => contradiction

end M0.Runtime.Geometry.Selection
