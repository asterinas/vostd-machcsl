import M0.Runtime.Allocation.Allocate

/-! The high-pool branch in early_alloc. Check the actual load of the
second cursor, the alignment calculation, the checked addition and the
unsigned comparison. The two failure edges share the unlock sequence. -/

namespace M0.Runtime.Allocation.Fallback
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks
open M0.Regions.Normalize

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : Pools.Arena} {m : Memory} {r : RegMap} {lo hi n : PAddr} {f : CallFrame}

def baseRegs (r : RegMap) (n lo hi : PAddr) (b : Pools.Arena) :=
  ((limitRegs r n lo b).set 11 hi).set 14 (hi + 4095)

def endRegs (r : RegMap) (n lo hi : PAddr) (b : Pools.Arena) :=
  (((baseRegs r n lo hi b).set 11 hi).set 13 (hi+n)).set 10 0

def chooseRegs (r : RegMap) (n lo hi : PAddr) (b : Pools.Arena) :=
  (endRegs r n lo hi b).set 10 (KA.allocator + 0x38)

theorem enter (p : imageBank.Within b.ram) (req : PageArgs lo n)
    (short : b.lowLimit.toNat < lo.toNat + n.toNat)
    (h : Fields b m lo 0 hi f) (sp : r.get 2 = f.sp)
    (align : r.get 10 = 4096) (amount : r.get 11 = n) :
    program.run b.ram KA.earlyAlloc ⟨r,m⟩ 11 =
      some ((rv_pc% KA.earlyAlloc [39]), ⟨limitRegs r n lo b,locked m (r.get 1) f⟩) := by
  have acq := (h.save (r.get 1)).acquire
  have taken : b.lowLimit.ult (lo + n) = true := by
    rw [BitVec.ult,req.noWrap]
    exact decide_eq_true short
  have step := limitCheck (r := r) (size := n) p acq
  rw [taken] at step
  have start : args r n = r := by
    unfold args
    rw [set_known r _ _ align,set_known r _ _ amount]
  conv => lhs; rw [← start]
  have hs : (args r n).get 2 = f.sp := sp
  refine first (prologue p hs h.stack) ?_
  refine first (acquire (r := args r n) (h.save (r.get 1))) ?_
  refine first (acquired _ _ _) ?_
  refine first (proceed _ _) ?_
  refine first (active p acq) ?_
  refine first (sizeCheck (r := r) req) ?_
  refine first (alignment _ _ _ _) ?_
  refine first (maskCheck _ _ _ _) ?_
  refine first (tailCheck p req acq) ?_
  refine first (sumCheck p req acq) ?_
  exact first step rfl

theorem readHigh (p : imageBank.Within b.ram) (h : Fields b m lo 1 hi f)
    (page : hi.toNat % 4096 = 0) :
    program.step b.ram (rv_pc% KA.earlyAlloc [39]) ⟨limitRegs r n lo b,m⟩ =
      some ((rv_pc% KA.earlyAlloc [42]), ⟨baseRegs r n lo hi b,m⟩) := by
  let t := limitRegs r n lo b
  have eq : program.step b.ram (rv_pc% KA.earlyAlloc [39]) ⟨t,m⟩ =
      (Act.run (rv_pc% KA.earlyAlloc [39]) (rv_pc% KA.earlyAlloc [40]) ⟨t,m⟩
        (.load .ld 11 12 0x38) b.ram).bind (suffixRun earlyAlloc_at39 1 b.ram) := by kernel_rfl
  have rest : suffixRun earlyAlloc_at39 1 b.ram ((rv_pc% KA.earlyAlloc [40]), ⟨t.set 11 hi,m⟩) =
      (Act.run (rv_pc% KA.earlyAlloc [41]) (rv_pc% KA.earlyAlloc [42])
        ⟨(t.set 11 hi).set 14 (applyWord (· + ·) 4095 hi),m⟩
        (.core (.simple (.branch .BLTU 14 11 0x48))) b.ram).bind (suffixRun earlyAlloc_at39 3 b.ram) := by
    unfold t
    kernel_rfl
  have top := hi.isLt
  have ok : MachCSL.bcond .BLTU ((baseRegs r n lo hi b).get 14)
      ((baseRegs r n lo hi b).get 11) = false := by
    change decide ((hi.toNat + 4095) % 2^64 < hi.toNat) = false
    exact decide_eq_false (by omega)
  rw [eq, load (op := .ld) (r := t) (d := 11) (rs := 12) (k := 0x38)
    (va := KA.allocator + 0x38) (a := alloc + 0x38) (by rfl) (by rfl)
    (imageLegal p (KA.allocator + 0x38) 8) h.last (by decide), Option.bind_some]
  change suffixRun earlyAlloc_at39 1 b.ram ((rv_pc% KA.earlyAlloc [40]), ⟨t.set 11 hi,m⟩) = _
  rw [rest,applyWord_eq,BitVec.add_comm (4095 : PAddr) hi]
  change (Act.run _ _ ⟨baseRegs r n lo hi b,m⟩ _ _).bind _ = _
  rw [branch (pc := (rv_pc% KA.earlyAlloc [41])) (k := 0x48) ok]
  rfl

theorem addHigh (page : hi.toNat % 4096 = 0) :
    program.step b.ram (rv_pc% KA.earlyAlloc [42]) ⟨baseRegs r n lo hi b,m⟩ =
      some ((if (hi+n).ult hi then (rv_pc% KA.earlyAlloc [50]) else (rv_pc% KA.earlyAlloc [46])),
        ⟨endRegs r n lo hi b,m⟩) := by
  let t := baseRegs r n lo hi b
  let a := applyWord (· &&& ·) (hi+4095) mask
  have eq : program.step b.ram (rv_pc% KA.earlyAlloc [42]) ⟨t,m⟩ =
      (Act.run (rv_pc% KA.earlyAlloc [45]) (rv_pc% KA.earlyAlloc [46])
        ⟨(((t.set 11 a).set 13 (applyWord (· + ·) a n)).set 10 0),m⟩
        (.core (.simple (.branch .BLTU 13 11 0x10))) b.ram).bind (suffixRun earlyAlloc_at42 4 b.ram) := by
    unfold t a
    kernel_rfl
  have exactBase : a = hi := by
    have := hi.isLt
    unfold a
    rw [applyWord_eq]
    exact Request.exact_mask hi page (by omega)
  rw [eq,exactBase,applyWord_eq]
  change (Act.run _ _ ⟨endRegs r n lo hi b,m⟩ _ _).bind _ = _
  cases e : (hi+n).ult hi
  · have ok : MachCSL.bcond .BLTU ((endRegs r n lo hi b).get 13)
        ((endRegs r n lo hi b).get 11) = false := e
    rw [branch (pc := (rv_pc% KA.earlyAlloc [45])) (k := 0x10) ok]
    rfl
  · have ok : MachCSL.bcond .BLTU ((endRegs r n lo hi b).get 13)
        ((endRegs r n lo hi b).get 11) = true := e
    rw [branchTaken (pc := (rv_pc% KA.earlyAlloc [45])) (k := 0x10) (dest := (rv_pc% KA.earlyAlloc [50])) ok]
    rfl

theorem compareHigh :
    program.step b.ram (rv_pc% KA.earlyAlloc [46]) ⟨endRegs r n lo hi b,m⟩ =
      some ((if b.highLimit.ult (hi+n) then (rv_pc% KA.earlyAlloc [50])
             else (rv_pc% KA.earlyAlloc [47])), ⟨endRegs r n lo hi b,m⟩) := by
  let t := endRegs r n lo hi b
  have eq : program.step b.ram (rv_pc% KA.earlyAlloc [46]) ⟨t,m⟩ =
      (Act.run (rv_pc% KA.earlyAlloc [46]) (rv_pc% KA.earlyAlloc [47]) ⟨t,m⟩
        (.core (.simple (.branch .BLTU 15 13 0xc))) b.ram).bind (suffixRun earlyAlloc_at46 1 b.ram) := by kernel_rfl
  rw [eq]
  cases e : b.highLimit.ult (hi+n)
  · have ok : MachCSL.bcond .BLTU (t.get 15) (t.get 13) = false := e
    rw [branch (pc := (rv_pc% KA.earlyAlloc [46])) (k := 0xc) ok]
    rfl
  · have ok : MachCSL.bcond .BLTU (t.get 15) (t.get 13) = true := e
    rw [branchTaken (pc := (rv_pc% KA.earlyAlloc [46])) (k := 0xc) (dest := (rv_pc% KA.earlyAlloc [50])) ok]
    rfl

theorem chooseHigh :
    program.step b.ram (rv_pc% KA.earlyAlloc [47]) ⟨endRegs r n lo hi b,m⟩ =
      some ((rv_pc% KA.earlyAlloc [48]),⟨chooseRegs r n lo hi b,m⟩) := by kernel_rfl

end M0.Runtime.Allocation.Fallback
