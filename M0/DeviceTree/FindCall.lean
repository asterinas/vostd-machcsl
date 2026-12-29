import M0.Layout.FdtKeys
import M0.DeviceTree.Structure

/-! Validate the first two basic blocks of Fdt::chosen without assuming
the offset, size, contents, or physical placement of the FDT structure. -/

namespace M0.Runtime.Find
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def keyVA := FdtKeys.chosen

def sites := Sites.chosen_at0 ++ Sites.chosen_at9
def code := Early.code sites

private def entry (r : RegMap) : RegMap :=
  ((r.set 2 (KA.sp - 0x3190)).set 10 (KA.sp - 0x110)).set 11 KA.deviceTree

private theorem entry_eq {pa : PAddr} {r : RegMap} (h : Chosen.Args pa r) : entry r = r := by
  simp only [entry, set_known r _ _ h.stack, set_known r _ _ h.out, set_known r _ _ h.tree]

private def saved (img : Image) (r : RegMap) : Bytes :=
  write (write (stackBytes img) 0xe68 8 (r.get 1)) 0xe60 8 (r.get 8)

private def withStack (img : Image) (pa : PAddr) (dt : File) (stack : Bytes) : Memory :=
  ⟨initStackPA, initStackSize, stack⟩ :: (Input.searchMemory img pa dt).tail

private def before (pa : PAddr) (dt : File) (r : RegMap) : RegMap :=
  let r := ((entry r).set 2 (KA.sp - 0x31f0)).set 14 KA.deviceTree
  let r := ((r.set 15 (start pa dt)).set 13 (length pa dt)).set 12 (size pa dt)
  r.set 11 (applyWord (· + ·) (length pa dt) (start pa dt))

private theorem appendRun (pc : Addr) (s : Early.State) (xs ys : List Site) :
    Early.run pc s (xs ++ ys) kernelWindow =
    (Early.run pc s xs kernelWindow).bind (fun q => Early.run q.1 q.2 ys kernelWindow) := by
  induction xs generalizing s pc with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append, Early.run, Early.run]
    split
    · rw [Option.bind_assoc]
      exact congrArg (Option.bind _) (funext fun q => ih q.1 q.2)
    rfl

private theorem runCore {i : Site} {ops : List Site} {pc : Addr} {r : RegMap} {m : Memory}
    (npc : Addr) (d : Reg) (v : Addr)
    (hp : pc = i.pc := by rfl)
    (ok : ∀ mem, i.act.run i.pc (i.row.npc i.pc) ⟨r, mem⟩ kernelWindow =
      some (npc, ⟨r.set d v, mem⟩) := by intro mem; kernel_rfl) :
    Early.run pc ⟨r,m⟩ (i :: ops) kernelWindow =
    Early.run npc ⟨r.set d v,m⟩ ops kernelWindow := by
  rw [Early.run, ite_eq_left hp, ok, Option.bind_some]

private theorem runStore {i : Site} {ops : List Site} {pc : Addr} {r : RegMap}
    {xs : Bytes} {m : Memory} (rt : Reg) (k : BitVec 12)
    (va npc : Addr) (off : Nat)
    (hp : pc = i.pc := by rfl) (ha : i.act = .store .sd 2 rt k := by rfl)
    (hn : i.row.npc i.pc = npc := by rfl)
    (sp : r.get 2 = KA.sp - 0x31f0 := by rfl)
    (he : KA.sp - 0x31f0 + BitVec.signExtend 64 k = va := by decide +kernel)
    (hl : legal va 8 kernelWindow = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) 8 = true := by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical va) = off := by decide +kernel) :
    Early.run pc ⟨r, ⟨initStackPA, initStackSize, xs⟩ :: m⟩ (i :: ops) kernelWindow =
    Early.run npc ⟨r, ⟨initStackPA, initStackSize, write xs off 8 (r.get rt)⟩ :: m⟩ ops kernelWindow := by
  change (Span.mk initStackPA initStackSize xs).covers (physical va) 8 = true at hc
  change (Span.mk initStackPA initStackSize xs).offset (physical va) = off at ho
  rw [Early.run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Store.run, Store.width, Store.value, withWord_eq, applyWord_eq, sp, he, hl,
    ite_true, access, hc, Span.set, ho, Option.map_some, Option.bind_some]

open M0.Rust.PostFdt in
private theorem runLoad {i : Site} {ops : List Site} {pc : Addr} {r : RegMap}
    {xs ys zs : Bytes} {m : Memory} (op : Load) (d rs : Reg) (k : BitVec 12)
    (va npc : Addr) (off : Nat)
    (hp : pc = i.pc := by rfl) (ha : i.act = .load op d rs k := by rfl)
    (hn : i.row.npc i.pc = npc := by rfl) (hd : (d != 0#5) = true := by decide)
    (he : effective r rs k = va := by kernel_rfl)
    (hl : legal va op.width kernelWindow = true := by decide +kernel)
    (hs : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical va) op.width = false := by decide +kernel)
    (hz : (Span.mk oncePA 4 (fun _ => 0)).covers (physical va) op.width = false := by decide +kernel)
    (hc : (Span.mk globalPA 56 (fun _ => 0)).covers (physical va) op.width = true := by decide +kernel)
    (ho : (Span.mk globalPA 56 (fun _ => 0)).offset (physical va) = off := by decide +kernel) :
    let mem := ⟨initStackPA, initStackSize, xs⟩ :: ⟨oncePA, 4, zs⟩ :: ⟨globalPA, 56, ys⟩ :: m
    Early.run pc ⟨r, mem⟩ (i :: ops) kernelWindow =
    Early.run npc ⟨r.set d (op.extend (Early.read ys off op.width)), mem⟩ ops kernelWindow := by
  change (Span.mk initStackPA initStackSize xs).covers (physical va) op.width = false at hs
  change (Span.mk oncePA 4 zs).covers (physical va) op.width = false at hz
  change (Span.mk globalPA 56 ys).covers (physical va) op.width = true at hc
  change (Span.mk globalPA 56 ys).offset (physical va) = off at ho
  unfold effective at he
  dsimp only
  rw [Early.run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Load.run, withWord_eq, applyWord_eq, he, hl, hd, Bool.and_self,
    ite_true, access, hs, hz, hc, Bool.false_eq_true, ite_false,
    Span.set, Span.read, ho, Option.map_some, Option.bind_some]

private theorem front (img : Image) (pa : PAddr) (dt : File) (r : RegMap) :
    Early.run KA.chosen ⟨entry r, Input.searchMemory img pa dt⟩ (Sites.chosen_at0.take 8) kernelWindow =
      some ((rv_pc% KA.chosen [8]), ⟨before pa dt r, withStack img pa dt (saved img r)⟩) := by
  simp only [Sites.chosen_at0, List.take_succ_cons, List.take_zero, Input.searchMemory]
  rw [runCore (rv_pc% KA.chosen [1]) 2 (KA.sp - 0x31f0),
    runStore 1 88 (KA.sp - 0x3198) (rv_pc% KA.chosen [2]) 0xe68,
    runStore 8 80 (KA.sp - 0x31a0) (rv_pc% KA.chosen [3]) 0xe60,
    runCore (rv_pc% KA.chosen [4]) 14 KA.deviceTree,
    runLoad .lwu 15 11 24 (KA.deviceTree + 24) (rv_pc% KA.chosen [5]) 24,
    runLoad .lwu 13 11 52 (KA.deviceTree + 52) (rv_pc% KA.chosen [6]) 52,
    runLoad .ld 12 11 8 (KA.deviceTree + 8) (rv_pc% KA.chosen [7]) 8]
  kernel_rfl

private theorem branch (pc npc : Addr) (imm : BitVec 13) (s : Early.State) (rest : List Site)
    (row : Row) (hd : row.op.ast = (Act.core (.simple (.branch .BLTU 12 11 imm))).ast)
    (hf : fetchOK pc) (hn : row.npc pc = npc)
    (ha : (pc + BitVec.signExtend 64 imm).toNat % 2 = 0)
    (hb : bcond .BLTU (s.regs.get 12) (s.regs.get 11) = false) :
    Early.run pc s (site pc (.core (.simple (.branch .BLTU 12 11 imm))) row hd hf :: rest) kernelWindow =
      Early.run npc s rest kernelWindow := by
  simp only [Early.run, site, ite_true, Act.run, Action.compute, computeSimple, ha, hn,
    withWord_eq, hb, Bool.false_eq_true, ite_false]
  rfl

def ptr (pa : PAddr) (dt : File) : Addr := applyWord (· + ·) (base pa dt) (start pa dt)

def stack (img : Image) (pa : PAddr) (dt : File) (r : RegMap) : Bytes :=
  write (write (saved img r) 0xe50 8 (ptr pa dt)) 0xe58 8 (length pa dt)

def regs (pa : PAddr) (dt : File) (r : RegMap) : RegMap :=
  let r := (((before pa dt r).set 8 (KA.sp - 0x110)).set 10 (base pa dt)).set 10 (ptr pa dt)
  let r := ((r.set 12 (PcRel.upper (rv_pc% KA.chosen [14]) keyVA)).set 10 (KA.sp - 0x31e8)).set 11 (KA.sp - 0x31b0)
  let r := ((r.set 12 (keyVA)).set 13 7).set 15 0
  (r.set 1 (PcRel.upper (rv_pc% KA.chosen [20]) KA.nodeFind)).set 1 (rv_pc% KA.chosen [22])

def result (img : Image) (pa : PAddr) (dt : File) (r : RegMap) : Early.State :=
  ⟨regs pa dt r, withStack img pa dt (stack img pa dt r)⟩

private theorem back (img : Image) (pa : PAddr) (dt : File) (r : RegMap) :
    Early.run (rv_pc% KA.chosen [9])
      ⟨before pa dt r, withStack img pa dt (saved img r)⟩ Sites.chosen_at9 kernelWindow =
    some (KA.nodeFind, result img pa dt r) := by
  simp only [Sites.chosen_at9, withStack, Input.searchMemory, List.tail_cons]
  rw [runCore (rv_pc% KA.chosen [10]) 8 (KA.sp - 0x110),
    runLoad .ld 10 14 0 KA.deviceTree (rv_pc% KA.chosen [11]) 0,
    runCore (rv_pc% KA.chosen [12]) 10 (ptr pa dt),
    runStore 10 64 (KA.sp - 0x31b0) (rv_pc% KA.chosen [13]) 0xe50,
    runStore 13 72 (KA.sp - 0x31a8) (rv_pc% KA.chosen [14]) 0xe58]
  kernel_rfl

theorem run {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (img : Image) (r : RegMap) (h : Chosen.Args pa r) :
    Early.run KA.chosen ⟨r, Input.searchMemory img pa dt⟩ sites kernelWindow =
      some (KA.nodeFind, result img pa dt r) := by
  have hs := front img pa dt r
  rw [entry_eq h] at hs
  rw [sites, ← List.take_append_drop 8 Sites.chosen_at0, List.append_assoc, appendRun, hs, Option.bind_some]
  let row := (Sites.chosen_at0[8]'(by decide +kernel)).row
  have step := branch (rv_pc% KA.chosen [8]) (rv_pc% KA.chosen [9]) 0x50
    ⟨before pa dt r, withStack img pa dt (saved img r)⟩ Sites.chosen_at9 row
    (by rfl) (by decide +kernel) (by rfl) (by decide +kernel) (within i)
  exact step.trans (back img pa dt r)

end M0.Runtime.Find
