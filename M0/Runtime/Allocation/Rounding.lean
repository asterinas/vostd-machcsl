import M0.Runtime.Allocation.Checks

/-! The low-pool comparison reads the high-pool field, rounds size and address,
checks the sum for overflow and compares it with the published limit.
The branch to the spare pool is never selected under Request.fits. -/

namespace M0.Runtime.Allocation
open M0.Regions.Normalize
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Blocks

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

def plusRegs (r : RegMap) (size tail : PAddr) :=
  ((tailRegs r size tail).set 15 4095).set 11 (applyWord (· + ·) size 4095)

def sumRegs (r : RegMap) (size tail : PAddr) (b : BootConfig) :=
  let u := ((plusRegs r size tail).set 15 (Pools.highEnd (layoutFor b))).set 16 mask
  ((u.set 10 size).set 11 tail).set 13 (tail + size)

def limitRegs (r : RegMap) (size tail : PAddr) (b : BootConfig) := (sumRegs r size tail b).set 17 (Pools.lowEnd (layoutFor b))

def updateRegs (r : RegMap) (size tail : PAddr) (b : BootConfig) :=
  (limitRegs r size tail b).set 10 (KA.allocator + 0x30)

variable {b : BootConfig} {m : Memory} {r : RegMap} {tail size upper : PAddr} {f : CallFrame}

theorem sumCheck (p : imageBank.Within b.ram) (req : PageArgs tail size) (h : Fields b m tail 1 upper f) :
    program.step b.ram (KA.earlyAlloc + 0x54) ⟨tailRegs r size tail,m⟩ =
      some (KA.earlyAlloc + 0x6e, ⟨sumRegs r size tail b,m⟩) := by
  have eq :
      program.step b.ram (KA.earlyAlloc + 0x54) ⟨tailRegs r size tail,m⟩ =
        (Act.run (KA.earlyAlloc+0x58) (KA.earlyAlloc+0x5a) ⟨plusRegs r size tail,m⟩
          (.load .ld 15 12 0x28) b.ram).bind (suffixRun b315 3 b.ram) := by kernel_rfl
  let len := applyWord (· &&& ·) (applyWord (· + ·) size 4095) mask
  let base := applyWord (· &&& ·) (tail + 4095) mask
  let u := ((plusRegs r size tail).set 15 (Pools.highEnd (layoutFor b))).set 16 mask
  have rounded :
      suffixRun b315 3 b.ram (KA.earlyAlloc+0x5a, ⟨(plusRegs r size tail).set 15 (Pools.highEnd (layoutFor b)),m⟩) =
        (Act.run (KA.earlyAlloc+0x6a) (KA.earlyAlloc+0x6e)
          ⟨((u.set 10 len).set 11 base).set 13 (applyWord (· + ·) base len),m⟩
          (.core (.simple (.branch .BLTU 13 11 0x12))) b.ram).bind (suffixRun b315 8 b.ram) := by
    unfold u len base
    kernel_rfl
  have hl : len = size := by
    unfold len
    rw [applyWord_eq, applyWord_eq, req.rounded.2.2]
  have hb : base = tail := by
    unfold base
    rw [applyWord_eq, req.rounded.2.1]
  rw [hl, hb, applyWord_eq] at rounded
  have ok : MachCSL.bcond .BLTU ((sumRegs r size tail b).get 13) ((sumRegs r size tail b).get 11) =
      false := req.monotone
  rw [eq, load (op := .ld) (r := plusRegs r size tail) (d := 15) (rs := 12) (k := 0x28)
    (va := KA.allocator + 0x28) (a := alloc + 0x28) (by rfl) (by rfl)
    (imageLegal p (KA.allocator + 0x28) 8) h.high (by decide), Option.bind_some]
  change suffixRun b315 3 b.ram (KA.earlyAlloc+0x5a, ⟨(plusRegs r size tail).set 15 (Pools.highEnd (layoutFor b)),m⟩) = _
  rw [rounded]
  change (Act.run (KA.earlyAlloc+0x6a) (KA.earlyAlloc+0x6e)
    ⟨sumRegs r size tail b,m⟩ (.core (.simple (.branch .BLTU 13 11 0x12))) b.ram).bind _ = _
  rw [branch (pc := KA.earlyAlloc+0x6a) (k := 0x12) ok]
  rfl

theorem limitCheck (p : imageBank.Within b.ram) (h : Fields b m tail 1 upper f) :
    program.step b.ram (KA.earlyAlloc + 0x6e) ⟨sumRegs r size tail b,m⟩ =
      some ((if (Pools.lowEnd (layoutFor b)).ult (tail + size) then KA.earlyAlloc + 0x7c
        else KA.earlyAlloc + 0x76), ⟨limitRegs r size tail b,m⟩) := by
  have eq :
      program.step b.ram (KA.earlyAlloc + 0x6e) ⟨sumRegs r size tail b,m⟩ =
        (Act.run (KA.earlyAlloc+0x6e) (KA.earlyAlloc+0x72) ⟨sumRegs r size tail b,m⟩
          (.load .ld 17 12 0x18) b.ram).bind (suffixRun b316 1 b.ram) := by kernel_rfl
  let u := limitRegs r size tail b
  have cmp :
      suffixRun b316 1 b.ram (KA.earlyAlloc+0x72, ⟨u,m⟩) =
        (Act.run (KA.earlyAlloc+0x72) (KA.earlyAlloc+0x76) ⟨u,m⟩
          (.core (.simple (.branch .BLTU 17 13 0xa))) b.ram).bind (suffixRun b316 2 b.ram) := by
    kernel_rfl
  rw [eq, load (op := .ld) (r := sumRegs r size tail b) (d := 17) (rs := 12) (k := 0x18)
    (va := KA.allocator + 0x18) (a := alloc + 0x18) (by rfl) (by rfl)
    (imageLegal p (KA.allocator + 0x18) 8) h.limit (by decide), Option.bind_some]
  change suffixRun b316 1 b.ram (KA.earlyAlloc+0x72, ⟨u,m⟩) = _
  rw [cmp]
  cases e : (Pools.lowEnd (layoutFor b)).ult (tail + size)
  · have ok : MachCSL.bcond .BLTU (u.get 17) (u.get 13) = false := e
    rw [branch (pc := KA.earlyAlloc+0x72) (k := 0xa) ok]
    rfl
  · have ok : MachCSL.bcond .BLTU (u.get 17) (u.get 13) = true := e
    rw [branchTaken (pc := KA.earlyAlloc+0x72) (k := 0xa) (dest := KA.earlyAlloc + 0x7c) ok]
    rfl

theorem choose (bank : RamBank) (r : RegMap) (size tail : PAddr) (b : BootConfig) (m : Memory) :
    program.step bank (KA.earlyAlloc + 0x76) ⟨limitRegs r size tail b,m⟩ =
      some (KA.earlyAlloc + 0x9a, ⟨updateRegs r size tail b,m⟩) := by kernel_rfl

end M0.Runtime.Allocation
