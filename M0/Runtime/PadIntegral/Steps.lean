import M0.Runtime.PadIntegral.Code

/-! Single instructions on a projected instruction list. The stack
accesses are parameterized by a checked slot on the active span. -/
namespace M0.Runtime.PadIntegral
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open M0.Early.Instruction (execute)

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {s : Stack} {bank : RamBank} {m : Memory} {xs : Bytes} {r : RegMap}
    {d rs rt : Reg} {pc npc sp : PAddr} {k : BitVec 12}
    {i : Nat} {ops : List Instruction}

theorem save (cell : Slot s bank sp k i) (base : r.get 2 = sp := by rfl) :
    execute bank pc ⟨r,s.mem xs m⟩ (⟨pc,npc,.store .sd 2 rt k⟩::ops) =
      execute bank npc ⟨r,s.mem (write xs (Format.Spill.slot s.top i) 8 (r.get rt)) m⟩ ops := by
  obtain ⟨hl,hc,ho⟩ := cell
  change (Span.mk s.base s.size xs).covers _ 8 = true at hc
  change (Span.mk s.base s.size xs).offset _ = _ at ho
  simp only [execute,ite_true,Act.run,Store.run,Store.width,Store.value,withWord_eq,
    applyWord_eq,base,hl,Stack.mem,access,hc,Span.set,ho,Option.map_some,Option.bind_some]

theorem pop (cell : Slot s bank sp k i) {x : PAddr}
    (saved : read xs (Format.Spill.slot s.top i) 8 = x)
    (base : r.get 2 = sp := by rfl) (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,s.mem xs m⟩ (⟨pc,npc,.load .ld d 2 k⟩::ops) =
      execute bank npc ⟨r.set d x,s.mem xs m⟩ ops := by
  obtain ⟨hl,hc,ho⟩ := cell
  change (Span.mk s.base s.size xs).covers _ 8 = true at hc
  change (Span.mk s.base s.size xs).offset _ = _ at ho
  have word : Report.Word (s.mem xs m) (physical (sp + BitVec.signExtend 64 k)) 8 x :=
    (Allocation.head_word hc).mpr (by rw [Span.read,ho]; exact saved)
  rw [execute,ite_eq_left rfl,Allocation.load (by rw [base]) rfl hl word nz,Option.bind_some]
  rfl

theorem core {a : Action} (d : Reg) (v : PAddr)
    (step : a.compute pc npc r [] bank = some (npc,⟨r.set d v,[]⟩) := by kernel_rfl) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core a⟩::ops) =
      execute bank npc ⟨r.set d v,m⟩ ops := by
  rw [execute,ite_eq_left rfl,Act.run,step,Option.map_some,Option.bind_some]

theorem adjust (val : PAddr) (he : r.get 2 + BitVec.signExtend 64 k = val) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.addi 2 2 k))⟩::ops) =
      execute bank npc ⟨r.set 2 val,m⟩ ops := by
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,applyWord_eq,
    he,ite_eq_left (by decide : (2 : Reg) ≠ 0),Option.map_some,Option.bind_some]

theorem literal (val : PAddr) (he : BitVec.signExtend 64 k = val := by rfl)
    (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.addi d 0 k))⟩::ops) =
      execute bank npc ⟨r.set d val,m⟩ ops := by
  have zero : r.get 0 = 0#64 := rfl
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,ite_eq_left nz,
    applyWord_eq,zero,he,BitVec.zero_add,Option.map_some,Option.bind_some]

theorem move (val : PAddr) (he : r.get rt = val := by rfl) (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.add d 0 rt))⟩::ops) =
      execute bank npc ⟨r.set d val,m⟩ ops := by
  have zero : r.get 0 = 0#64 := rfl
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,ite_eq_left nz,
    applyWord_eq,zero,he,BitVec.zero_add,Option.map_some,Option.bind_some]

theorem load {op : Load} {a : PAddr} {x : BitVec (8*op.width)}
    (word : Read bank m a op.width x) (he : r.get rs + BitVec.signExtend 64 k = a := by rfl)
    (nz : d ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.load op d rs k⟩::ops) =
      execute bank npc ⟨r.set d (op.extend x),m⟩ ops := by
  rw [execute,ite_eq_left rfl,Allocation.load he rfl word.1 word.2 nz,Option.bind_some]

theorem branch {op : bop} {imm : BitVec 13} {dest : PAddr} (taken : Bool)
    (even : dest.toNat % 2 = 0) (cond : bcond op (r.get rs) (r.get rt) = taken)
    (target : pc + BitVec.signExtend 64 imm = dest := by rw [BitVec.add_assoc]; rfl)
    (nz : rs ≠ 0 := by decide) :
    execute bank pc ⟨r,m⟩ (⟨pc,npc,.core (.simple (.branch op rs rt imm))⟩::ops) =
      execute bank (if taken then dest else npc) ⟨r,m⟩ ops := by
  simp only [execute,ite_true,Act.run,Action.compute,computeSimple,target,ite_eq_left (And.intro nz even),
    withWord_eq,cond,Option.map_some,Option.bind_some]

theorem jump {dest : PAddr} (target : jumpPc (r.get rs) = dest) :
    execute bank pc ⟨r,m⟩ [⟨pc,npc,.core (.jalr 0 rs 0)⟩] = some (dest,⟨r,m⟩) := by
  simp only [execute,ite_true,Act.run,Action.compute,Option.map_some,Option.bind_some,withWord_eq]
  change some (jumpPc (r.get rs + 0#64),Early.State.mk r m) = _
  rw [BitVec.add_zero,target]

end M0.Runtime.PadIntegral
