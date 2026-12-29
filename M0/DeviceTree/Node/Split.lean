import M0.Code.LinkedProgram
import M0.DeviceTree.Node.Local

/-! The first path component of /chosen is the empty string. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 8000000
set_option maxRecDepth 131072

def callRegs (r : RegMap) : RegMap :=
  ((((r.set 2 (KA.sp - 0x31f0)).set 11 (KA.sp - 0x31b0)).set 12 Find.keyVA).set 13 7).set 14 KA.deviceTree

def slash (ro : Bytes) : Bytes := fun j => if j = Find.keyOff then 47 else ro j

def initial (r : RegMap) (st ro : Bytes) : Early.State :=
  ⟨callRegs r, [⟨initStackPA, initStackSize, st⟩, ⟨0, 0, fun _ => 0⟩,
    ⟨initRoPA, initRoSize, slash ro⟩]⟩

def split (r : RegMap) (st ro : Bytes) :=
  ((localRun program KA.nodeFind (initial r st ro) 19).getD (0, initial r st ro)).2

theorem split_at (r : RegMap) (st ro : Bytes) :
    localRun program KA.nodeFind (initial r st ro) 19 = some ((rv_pc% KA.nodeFind [38]), split r st ro) := by
  kernel_rfl

def splitStack (r : RegMap) (st ro : Bytes) : Bytes :=
  ((split r st ro).mem.headD ⟨0, 0, fun _ => 0⟩).bytes

def frame (r : RegMap) (st : Bytes) (m : Memory) : Early.State :=
  ⟨r, ⟨initStackPA, initStackSize, st⟩ :: m⟩


private def entered (r : RegMap) (st ro : Bytes) :=
  ((localRun program KA.nodeFind (initial r st ro) 17).getD (0, initial r st ro)).2

private def pushed (r : RegMap) (st ro : Bytes) :=
  ((entered r st ro).mem.headD ⟨0, 0, fun _ => 0⟩).bytes

private def restore (s : Early.State) :=
  ((Early.run (rv_pc% KA.splitNext [87]) s (Blocks.splitNext_at87.sites.getD []) localBank).getD (0,s)).2

private theorem savedTree (r : RegMap) (st ro : Bytes) :
    read (pushed r st ro) 0xca0 8 = KA.deviceTree := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show pushed r st ro 0xca0 = nthByte (n := 8) KA.deviceTree 0 by kernel_rfl)
  · exact (show pushed r st ro 0xca1 = nthByte (n := 8) KA.deviceTree 1 by kernel_rfl)
  · exact (show pushed r st ro 0xca2 = nthByte (n := 8) KA.deviceTree 2 by kernel_rfl)
  · exact (show pushed r st ro 0xca3 = nthByte (n := 8) KA.deviceTree 3 by kernel_rfl)
  · exact (show pushed r st ro 0xca4 = nthByte (n := 8) KA.deviceTree 4 by kernel_rfl)
  · exact (show pushed r st ro 0xca5 = nthByte (n := 8) KA.deviceTree 5 by kernel_rfl)
  · exact (show pushed r st ro 0xca6 = nthByte (n := 8) KA.deviceTree 6 by kernel_rfl)
  · exact (show pushed r st ro 0xca7 = nthByte (n := 8) KA.deviceTree 7 by kernel_rfl)

private theorem savedOut (r : RegMap) (st ro : Bytes) :
    read (pushed r st ro) 0xcb0 8 = (applyWord (· + ·) 0 (r.get 10)) := by
  apply bv_eq_of_bytes (n := 8)
  intro j hj
  rw [nth_read _ _ _ _ hj]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show pushed r st ro 0xcb0 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 0 by kernel_rfl)
  · exact (show pushed r st ro 0xcb1 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 1 by kernel_rfl)
  · exact (show pushed r st ro 0xcb2 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 2 by kernel_rfl)
  · exact (show pushed r st ro 0xcb3 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 3 by kernel_rfl)
  · exact (show pushed r st ro 0xcb4 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 4 by kernel_rfl)
  · exact (show pushed r st ro 0xcb5 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 5 by kernel_rfl)
  · exact (show pushed r st ro 0xcb6 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 6 by kernel_rfl)
  · exact (show pushed r st ro 0xcb7 = nthByte (n := 8) (applyWord (· + ·) 0 (r.get 10)) 7 by kernel_rfl)

private theorem reload {i : Site} {ops : List Site} {pc : PAddr}
    {r : RegMap} {st : Bytes} {m : Memory}
    (d : Reg) (k : BitVec 12) (npc : PAddr) (off : Nat)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load .ld d 2 k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl) (hd : (d != 0#5) = true := by decide)
    (sp : r.get 2 = KA.sp - 0x33a0 := by rfl)
    (hl : legal (KA.sp - 0x33a0 + BitVec.signExtend 64 k) 8 localBank = true := by decide +kernel)
    (hc : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
        (physical (KA.sp - 0x33a0 + BitVec.signExtend 64 k)) 8 = true := by decide +kernel)
    (ho : (Span.mk initStackPA initStackSize (fun _ => 0)).offset
        (physical (KA.sp - 0x33a0 + BitVec.signExtend 64 k)) = off := by decide +kernel) :
    Early.run pc (frame r st m) (i :: ops) localBank =
      Early.run npc (frame (r.set d (read st off 8)) st m) ops localBank := by
  change (Span.mk initStackPA initStackSize st).covers
    (physical (KA.sp - 0x33a0 + BitVec.signExtend 64 k)) 8 = true at hc
  change (Span.mk initStackPA initStackSize st).offset
    (physical (KA.sp - 0x33a0 + BitVec.signExtend 64 k)) = off at ho
  rw [Early.run, ite_eq_left hp, ha, hn]
  simp only [Act.run, Load.run, frame, withWord_eq, applyWord_eq, sp, Load.width, Load.extend,
    hl, hd, Bool.and_self, ite_true, access, hc, Span.set, Span.read, ho, Option.map_some, Option.bind_some]

private theorem restored (r : RegMap) (st : Bytes) (m : Memory) :
    (restore (frame (r.set 2 (KA.sp - 0x33a0)) st m)).regs.get 18 = read st 0xca0 8 ∧
    (restore (frame (r.set 2 (KA.sp - 0x33a0)) st m)).regs.get 8 = read st 0xcb0 8 := by
  simp only [restore, Blocks.splitNext_at87, basic, Option.getD_some]
  rw [reload 1 0x58 (rv_pc% KA.splitNext [88]) 0xcb8,
      reload 8 0x50 (rv_pc% KA.splitNext [89]) 0xcb0,
      reload 9 0x48 (rv_pc% KA.splitNext [90]) 0xca8,
      reload 18 0x40 (rv_pc% KA.splitNext [91]) 0xca0,
      reload 19 0x38 (rv_pc% KA.splitNext [92]) 0xc98,
      reload 20 0x30 (rv_pc% KA.splitNext [93]) 0xc90,
      reload 21 0x28 (rv_pc% KA.splitNext [94]) 0xc88,
      reload 22 0x20 (rv_pc% KA.splitNext [95]) 0xc80,
      reload 23 0x18 (rv_pc% KA.splitNext [96]) 0xc78,
      reload 24 0x10 (rv_pc% KA.splitNext [97]) 0xc70,
      reload 25 0x8 (rv_pc% KA.splitNext [98]) 0xc68,
      reload 26 0x0 (rv_pc% KA.splitNext [99]) 0xc60]
  exact ⟨rfl,rfl⟩

private theorem tree (r : RegMap) (st ro : Bytes) :
    (split r st ro).regs.get 18 = KA.deviceTree ∧ (split r st ro).regs.get 8 = r.get 10 := by
  have out : (split r st ro).regs = (restore (entered r st ro)).regs := by kernel_rfl
  have shape : entered r st ro = frame (entered r st ro).regs (pushed r st ro)
      [⟨0, 0, fun _ => 0⟩, ⟨initRoPA, initRoSize, slash ro⟩] := by kernel_rfl
  have sp : (entered r st ro).regs.get 2 = KA.sp - 0x33a0 := by kernel_rfl
  rw [out, shape]
  have hh := restored (entered r st ro).regs (pushed r st ro)
    [⟨0, 0, fun _ => 0⟩, ⟨initRoPA, initRoSize, slash ro⟩]
  rw [set_known _ _ _ sp] at hh
  refine ⟨hh.1.trans (savedTree r st ro), hh.2.trans ?_⟩
  rw [savedOut, applyWord_eq]
  simp

structure Split (r : RegMap) : Prop where
  sp : r.get 2 = KA.sp - 0x3340
  slice : r.get 9 = KA.sp - 0x31b0
  first : r.get 10 = Find.keyVA
  len : r.get 11 = 0
  tree : r.get 18 = KA.deviceTree

private theorem ready (r : RegMap) (st ro : Bytes) : Split (split r st ro).regs := by
  let t := (split r st ro).regs
  have v : (t.get 2 == KA.sp - 0x3340 && t.get 9 == KA.sp - 0x31b0 &&
      t.get 10 == Find.keyVA && t.get 11 == 0) = true := by dsimp only [t]; kernel_rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at v
  exact ⟨v.1.1.1, v.1.1.2, v.1.2, v.2, (tree r st ro).1⟩

private theorem shape (r : RegMap) (st ro : Bytes) :
    (split r st ro).mem = [⟨initStackPA, initStackSize, splitStack r st ro⟩,
      ⟨0, 0, fun _ => 0⟩, ⟨initRoPA, initRoSize, slash ro⟩] := by
  kernel_rfl

private theorem preserved (r : RegMap) (st ro : Bytes) :
    read (splitStack r st ro) 0xe50 8 = read st 0xe50 8 ∧
    read (splitStack r st ro) 0xe58 8 = read st 0xe58 8 := by
  constructor <;> kernel_rfl

/-- The iterator has returned the empty component before the slash.
Keep the cursor and the descriptor needed to obtain "chosen" next. -/
def Slash (st : Bytes) : Prop :=
  read st 0xd10 8 = 1 ∧ read st 0xd18 8 = 1 ∧ read st 0xd20 8 = 7 ∧
  read st 0xd28 8 = Find.keyVA ∧ st 0xd58 = 1 ∧ st 0xd59 = 0

private theorem slashState (r : RegMap) (st ro : Bytes) : Slash (splitStack r st ro) := by
  let t := splitStack r st ro
  have h : (read t 0xd10 8 == 1 && read t 0xd18 8 == 1 && read t 0xd20 8 == 7 &&
      read t 0xd28 8 == Find.keyVA && t 0xd58 == 1 && t 0xd59 == 0) = true := by
    dsimp only [t]
    kernel_rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem splitPath (c : Context) (r : RegMap) (st ro : Bytes) :
    ∃ r' st',
      program.run c.bank KA.nodeFind
        (frame (callRegs r) st (c.blob :: ⟨initRoPA, initRoSize, slash ro⟩ :: c.rest)) 19 =
          some ((rv_pc% KA.nodeFind [38]), frame r' st' (c.blob :: ⟨initRoPA, initRoSize, slash ro⟩ :: c.rest)) ∧
      Split r' ∧ Slash st' ∧ r'.get 8 = r.get 10 ∧ read st' 0xe50 8 = read st 0xe50 8 ∧ read st' 0xe58 8 = read st 0xe58 8 := by
  refine ⟨_, _, ?_, ready r st ro, slashState r st ro, (tree r st ro).2, preserved r st ro⟩
  have h := c.run (split_at r st ro)
  rw [Context.expand, Context.expand, shape] at h
  exact h

end M0.Runtime.Node
