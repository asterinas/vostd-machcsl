import M0.Runtime.Kspace.Table.Cursor.Child.Record

/-! Install the entry and call alloc_entry. Both the token and source
are read from the live frame after the three stores have completed. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

theorem keepArgs {m n : Memory} {q : PAddr} {k : Nat} (layout : New.Layout d)
    (args : New.FrameArgs m d source hi) (w : Writes m n q k)
    (sep : initStackPA.toNat + (d-240+64) ≤ q.toNat ∨
      q.toNat + k ≤ initStackPA.toNat + (d-240+8)) : New.FrameArgs n d source hi := by
  have one (j : Nat) (al : j % 8 = 0) (lo : 8 ≤ j) (hi : j ≤ 56) {v}
      (ok : PadIntegral.Read imageBank m (New.sp d + BitVec.ofNat 64 j) 8 v) :
      PadIntegral.Read imageBank n (New.sp d + BitVec.ofNat 64 j) 8 v := by
    have off := (layout.slot j al (by omega)).2
    exact ⟨ok.1,w.keep ok.2 (by unfold apart; omega)⟩
  exact ⟨one 8 (by decide) (by decide) (by decide) args.output,
    one 16 (by decide) (by decide) (by decide) args.ending,
    one 24 (by decide) (by decide) (by decide) args.bias,
    one 32 (by decide) (by decide) (by decide) args.offset,
    one 40 (by decide) (by decide) (by decide) args.mask,
    one 48 (by decide) (by decide) (by decide) args.token,
    one 56 (by decide) (by decide) (by decide) args.location⟩

def sent (s : State) (d : Nat) (source : PAddr) :=
  let t := (s.set 10 (New.sp d + 64)).set 11 (Stack.addr d + 327)
  let t := t.set 12 source
  (t.set 1 (PcRel.upper callPC KA.tableAllocEntry)).set 1 afterPC

theorem sendRun (stack : s.regs.get 2 = New.sp d) (args : New.FrameArgs s.mem d source hi) :
    Early.run allocPC s send imageBank = some (KA.tableAllocEntry,sent s d source) := by
  apply Instruction.link (ops := rv_ops% send) (by kernel_rfl)
  erw [Steps.addi (New.sp d + 64) (by exact congrArg (· + 64) stack),
    PadIntegral.load (op := .ld) (x := Stack.addr d + 327) args.token
      (by exact congrArg (· + 48) stack),
    PadIntegral.load (op := .ld) (x := source) args.location
      (by exact congrArg (· + 56) stack),
    PadIntegral.core 1 (PcRel.upper callPC KA.tableAllocEntry)]
  kernel_rfl

def dispatched (t : State) (a : PAddr) (d i : Nat) (source : PAddr) :=
  sent (recorded (checked t a i) d i) d source

theorem dispatchAt {l : BitVec 8} {rank : PAddr} (layout : New.Layout d) (h : GuardedAt b s t a l rank d source hi i) :
    Early.run recordPC (checked t a i) (record ++ send) imageBank =
      some (KA.tableAllocEntry,dispatched t a d i source) := by
  have init := recordRun (s := checked t a i) layout h.space h.stack h.index rfl
  have args := keepArgs layout h.locals (footprint layout t i) (.inl (Nat.le_of_eq (area layout).start.symm))
  exact Early.run_chain init (sendRun (s := recorded (checked t a i) d i) h.stack args)

theorem dispatch (layout : New.Layout d) (h : Guarded b s t a limit x d source lo hi i) :
    Early.run recordPC (checked t a i) (record ++ send) imageBank =
      some (KA.tableAllocEntry,dispatched t a d i source) :=
  dispatchAt layout h.toAt

end M0.Runtime.Kspace.Table.Cursor.Child
