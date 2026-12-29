import M0.Runtime.Allocation.PackAccess

/-! At a short cpu@ name, count_processors builds an FdtNode argument
for usable_harts. The first 56 bytes are copied out of the iterator,
the name and length are supplied by registers, and the last 40 bytes
are copied out of the child. -/

namespace M0.Runtime.Allocation.Processors.Pack
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

def xsA : List Op :=
  [⟨2,10,0x20⟩,⟨2,11,0x28⟩,⟨2,12,0x30⟩,⟨2,13,0x38⟩,
   ⟨2,14,0x18⟩,⟨2,15,0x10⟩,⟨2,16,8⟩,⟨21,17,32⟩]
def ysA : List Op :=
  [⟨2,10,0x130⟩,⟨2,11,0x138⟩,⟨2,12,0x140⟩,⟨2,13,0x148⟩]
def xsB : List Op :=
  [⟨21,10,0⟩,⟨21,11,8⟩,⟨21,12,16⟩,⟨21,13,24⟩]
def ysB : List Op :=
  [⟨22,17,32⟩,⟨2,16,0x118⟩,⟨2,15,0x120⟩,⟨2,14,0x128⟩,⟨2,20,0x150⟩,⟨2,27,0x158⟩,
   ⟨22,10,0⟩,⟨22,11,8⟩,⟨22,12,16⟩,⟨22,13,24⟩]

def afterA (r : RegMap) (m : Memory) := updated (get m) r xsA
def afterB (r : RegMap) (m : Memory) := updated (get m) (afterA r m) xsB
def ret := rv_pc% KA.processorCount [129]
def args (r : RegMap) := ((r.set 10 ptr).set 1 (PcRel.upper (rv_pc% KA.processorCount [127]) KA.usableHarts)).set 1 ret

variable {b : BootConfig} {m : Memory} {r : RegMap} {i : Nat}

theorem step {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (w : Work m) :
    ∃ t, program.step b.ram Name.buildPC ⟨r,m⟩ =
        some (KA.usableHarts,⟨args (afterB r m),t⟩) ∧
      Live (afterB r m) i ∧ Writes m t pa 0x70 ∧
      Written (afterA r m) t ysA ∧ Written (afterB r m) t ysB ∧ SameRest m t := by
  have head : program.step b.ram Name.buildPC ⟨r,m⟩ =
      schedule false b.ram (suffixRun processorCount_at100 8 b.ram) Name.buildPC xsA
        (Name.buildPC,⟨r,m⟩) := by kernel_rfl
  have mid (q : RegMap) (t : Memory) : suffixRun processorCount_at100 8 b.ram ((rv_pc% KA.processorCount [108]),⟨q,t⟩) =
      schedule true b.ram (suffixRun processorCount_at100 12 b.ram) (rv_pc% KA.processorCount [108]) ysA
        ((rv_pc% KA.processorCount [108]),⟨q,t⟩) := by kernel_rfl
  have mid' (q : RegMap) (t : Memory) : suffixRun processorCount_at100 12 b.ram ((rv_pc% KA.processorCount [112]),⟨q,t⟩) =
      schedule false b.ram (suffixRun processorCount_at100 16 b.ram) (rv_pc% KA.processorCount [112]) xsB
        ((rv_pc% KA.processorCount [112]),⟨q,t⟩) := by kernel_rfl
  have mid'' (q : RegMap) (t : Memory) : suffixRun processorCount_at100 16 b.ram ((rv_pc% KA.processorCount [116]),⟨q,t⟩) =
      schedule true b.ram (suffixRun processorCount_at100 26 b.ram) (rv_pc% KA.processorCount [116]) ysB
        ((rv_pc% KA.processorCount [116]),⟨q,t⟩) := by kernel_rfl
  have end' (q : RegMap) (t : Memory) (stack : q.get 2 = sp) :
      suffixRun processorCount_at100 26 b.ram ((rv_pc% KA.processorCount [126]),⟨q,t⟩) =
        some (KA.usableHarts,⟨args q,t⟩) := by
    have e : suffixRun processorCount_at100 26 b.ram ((rv_pc% KA.processorCount [126]),⟨q.set 2 sp,t⟩) =
        some (KA.usableHarts,⟨args (q.set 2 sp),t⟩) := by kernel_rfl
    rwa [set_known _ _ _ stack] at e
  obtain ⟨l₁,h₁,_⟩ := loads p h w (.refl _ _ _) (suffixRun processorCount_at100 8 b.ram)
    Name.buildPC xsA (by decide +kernel)
  obtain ⟨u,s₁,w₁,y₁,_,tail₁⟩ := stores p h₁ w (.refl _ _ _) (suffixRun processorCount_at100 12 b.ram)
    (rv_pc% KA.processorCount [108]) ysA (by decide +kernel) (by decide +kernel)
  obtain ⟨l₂,h₂,_⟩ := loads p h₁ w w₁ (suffixRun processorCount_at100 16 b.ram)
    (rv_pc% KA.processorCount [112]) xsB (by decide +kernel)
  obtain ⟨t,s₂,w₂,y₂,keep,tail₂⟩ := stores p h₂ w w₁ (suffixRun processorCount_at100 26 b.ram)
    (rv_pc% KA.processorCount [116]) ysB (by decide +kernel) (by decide +kernel)
  have sep : ∀ c ∈ ysA, ∀ d ∈ ysB, apart d.addr 8 c.addr 8 := by decide +kernel
  refine ⟨t,?_,h₂,w₂,fun c hc => keep _ _ (y₁ c hc) (sep c hc),y₂,tail₁.trans tail₂⟩
  exact head.trans (l₁.trans ((mid _ _).trans (s₁.trans ((mid' _ _).trans
    (l₂.trans ((mid'' _ _).trans (s₂.trans (end' _ _ h₂.stack))))))))

end M0.Runtime.Allocation.Processors.Pack
