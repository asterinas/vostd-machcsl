import M0.Code.Project
import M0.Runtime.Kspace.Pool.Balance.Spec
import M0.Runtime.PadIntegral.Bitwise
import M0.Runtime.Metadata.Steps
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! The two copies of the order calculation are byte-for-byte equal
up to the final branch. Check that relocation once and execute one
shared sequence for every nonzero page count. -/
namespace M0.Runtime.Kspace.Pool.Balance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open PadIntegral (combine literal core)
open Buddy (mask1 mask2 mask4 sumBytes byteCount spread)

set_option maxRecDepth 16384
set_option maxHeartbeats 4400000

private def slide (inward : Bool) (pc : PAddr) :=
  if inward then pc else pc + (countPC false - countPC true)

private def ops (inward : Bool) :=
  let body := rv_ops% ((count true).take 45)
  let translated := body.map fun op => {op with pc := slide inward op.pc, npc := slide inward op.npc}
  translated ++ [⟨slide inward (rv_pc% KA.poolBalance [68]),
    slide inward (rv_pc% KA.poolBalance [69]),
    .core (.simple (.branch .BNE 13 14 (if inward then 0x174 else 0x60)))⟩]

private theorem checked (inward : Bool) :
    (count inward).map Site.instruction = ops inward := by
  cases inward <;> kernel_rfl

private def raw (x : PAddr) := (0xffffffff : PAddr) &&& (63 - (byteCount (~~~(spread x 6)) >>> 56))

private theorem order_eq {p : Inputs} {d : Bool} (nz : p.pages d ≠ 0) : raw (p.pages d) = p.order d := by
  have nonzero : (p.pages d).toNat ≠ 0 := by
    intro eq
    exact nz (BitVec.eq_of_toNat_eq eq)
  have top : (p.pages d).toNat.log2 < 64 := (Nat.log2_lt nonzero).mpr (p.pages d).isLt
  have masks : ∀ n : Fin 64,
      (0xffffffff : PAddr) &&& (63 - (byteCount (~~~(BitVec.ofNat 64 (2^(n.val+1)-1))) >>> 56)) =
      BitVec.ofNat 64 n.val := by decide +kernel
  rw [Inputs.order,ite_eq_right nz,raw,Buddy.fill nonzero]
  exact masks ⟨_,top⟩

structure Args (s : State) (p : Inputs) (d : Bool) : Prop where
  pool : s.regs.get 10 = p.pool
  slot : s.regs.get 11 = p.cell
  mask : s.regs.get 12 = 0xffffffff
  flag : s.regs.get 13 ≠ 2
  pages : s.regs.get 14 = p.pages d

structure Value (s : State) (p : Inputs) (d : Bool) : Prop where
  pool : s.regs.get 10 = p.pool
  slot : s.regs.get 11 = p.cell
  order : s.regs.get 12 = p.order d

variable {s : State} {p : Inputs} {d : Bool}

def acquirePC (inward : Bool) : PAddr :=
  if inward then rv_pc% KA.poolBalance [69] else rv_pc% KA.poolBalance [144]

def afterCount (d held : Bool) := if held then callPC d else acquirePC d

/-- A held lock can be reused. Otherwise both directions request it. -/
structure OrderArgs (s : State) (p : Inputs) (d held : Bool) : Prop where
  pool : s.regs.get 10 = p.pool
  slot : s.regs.get 11 = p.cell
  mask : s.regs.get 12 = 0xffffffff
  flag : bcond .BNE (s.regs.get 13) 2 = held
  pages : s.regs.get 14 = p.pages d

theorem Args.held (h : Args s p d) : OrderArgs s p d true :=
  ⟨h.pool,h.slot,h.mask,by simp only [bcond,bne_iff_ne]; exact h.flag,h.pages⟩

variable {held : Bool}

private def computed (s : State) (p : Inputs) (d held : Bool) (out : Option (PAddr × State)) : Prop :=
  ∃ t, out = some (afterCount d held,t) ∧ t.mem = s.mem ∧ Value t p d

theorem countAt (h : OrderArgs s p d held) (nz : p.pages d ≠ 0) :
    ∃ t, Early.run (countPC d) s (count d) imageBank = some (afterCount d held,t) ∧
      t.mem = s.mem ∧ Value t p d := by
  let x := s.regs.get 14
  let v := ~~~(spread x 6)
  let a := (v >>> 1) &&& mask1
  let b := v - a
  let c := ((b >>> 2) &&& mask2) + (b &&& mask2)
  let bits := (c + (c >>> 4)) &&& mask4
  let bitsum := bits * sumBytes
  let n := s.regs.get 12 &&& (63 - (bitsum >>> 56))
  have target : n = p.order d := by
    have swap : c = (b &&& mask2) + ((b >>> 2) &&& mask2) := BitVec.add_comm _ _
    unfold n bitsum bits
    rw [swap,h.mask,← order_eq nz,← h.pages]
    rfl
  have byteMask : 0x0f0f1000#64 + (0xf0f#12).signExtend 64 = 0x0f0f0f0f#64 := by decide +kernel
  have mask1Eq : 0x55555555#64 + (0x55555555#64 <<< 32) = mask1 := by decide +kernel
  have mask2Eq : 0x33333333#64 + (0x33333333#64 <<< 32) = mask2 := by decide +kernel
  have mask4Eq : (0x0f0f0f0f#64 <<< 32) + 0x0f0f0f0f#64 = mask4 := by decide +kernel
  have sumBytesEq : 0x01010101#64 + (0x01010101#64 <<< 32) = sumBytes := by decide +kernel
  have head : countPC d = slide d (rv_pc% KA.poolBalance [23]) := by cases d <;> kernel_rfl
  have complement : spread x 6 ^^^ BitVec.allOnes 64 = v := BitVec.xor_allOnes
  have dest : slide d (rv_pc% KA.poolBalance [68]) +
      (if d then 0x174#13 else 0x60#13).signExtend 64 = callPC d := by cases d <;> kernel_rfl
  change computed s p d held (Early.run (countPC d) s (count d) imageBank)
  rw [Instruction.project,checked,head]
  simp only [ops,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  erw [Segment.shr (x >>> 1),combine (spread x 1),
      Segment.shr (spread x 1 >>> 2),combine (spread x 2),
      Segment.shr (spread x 2 >>> 4),combine (spread x 3),
      Segment.shr (spread x 3 >>> 8),core 16 0x55555000,combine (spread x 4),
      core 15 0x33333000,Segment.shr (spread x 4 >>> 16),Steps.addi 0x55555555 (by kernel_rfl),
      combine (spread x 5),Steps.addi 0x33333333 (by kernel_rfl),Segment.shr (spread x 5 >>> 32),
      Segment.shl (0x55555555#64 <<< 32),combine (spread x 6),
      Segment.shl (0x33333333#64 <<< 32),Steps.alu v (by exact complement),
      Segment.add mask1 (by exact mask1Eq),Segment.shr (v >>> 1),Segment.add mask2 (by exact mask2Eq),Segment.mask a,
      core 17 0x0f0f1000,Steps.sub b,Segment.mask (b &&& mask2),Segment.shr (b >>> 2),
      Segment.mask ((b >>> 2) &&& mask2),core 15 0x01010000,Steps.addi 0x0f0f0f0f (by exact byteMask),
      Segment.add c,Steps.addi 0x01010101 (by kernel_rfl),Segment.shr (c >>> 4),Segment.add (c + (c >>> 4)),
      Segment.shl (0x0f0f0f0f#64 <<< 32),Segment.add mask4 (by exact mask4Eq),Segment.shl (0x01010101#64 <<< 32),
      Segment.mask bits,Segment.add sumBytes (by exact sumBytesEq),Steps.alu bitsum,Segment.shr (bitsum >>> 56),
      literal 63,Steps.sub (63 - (bitsum >>> 56)),literal 2,Segment.mask n,
      PadIntegral.branch (dest := callPC d) held (by cases d <;> decide +kernel)
        (by exact h.flag) (by exact dest)]
  have npcEq : (if held then callPC d else slide d (rv_pc% KA.poolBalance [69])) =
      afterCount d held := by cases held <;> cases d <;> kernel_rfl
  rw [npcEq]
  exact ⟨_,rfl,rfl,h.pool,h.slot,target⟩

theorem countRun (h : Args s p d) (nz : p.pages d ≠ 0) :
    ∃ t, Early.run (countPC d) s (count d) imageBank = some (callPC d,t) ∧
      t.mem = s.mem ∧ Value t p d :=
  countAt h.held nz

end M0.Runtime.Kspace.Pool.Balance
