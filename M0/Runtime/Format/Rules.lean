import M0.Code.Advance
import M0.Layout.DecodedAddress
import M0.Runtime.Format.Path
import M0.Code.Block

/-! Basic steps used by the formatting path and data obligations for
the linked log record. Loads still require ownership in the live state. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

def formatString := FrameMeta.logFormat
def vtable := FrameMeta.logWriter
def levelSizes := rv_addr% KA.formatSnapshot [rv_next% levelPC [1],rv_next% levelPC [2]]
def levelNames := KA.fmtNames
def infoText := KA.fmtInfoText

def Literal (img : Image) (va : PAddr) (n : Nat) (x : BitVec (8*n)) : Prop :=
  (constants img).covers (physical va) n = true ∧ (constants img).read (physical va) n = x

structure Tables (img : Image) : Prop where
  tag : Literal img formatString 1 0xc0
  writer : Literal img (vtable+24) 8 writerPC
  size : Literal img (levelSizes+6) 1 4
  name : Literal img (levelNames+48) 8 infoText
  first : Literal img infoText 1 0x49

theorem Literal.word {img : Image} {m : Memory} {va : PAddr} {n : Nat} {x : BitVec (8*n)}
    (h : Literal img va n x) (ro : ReadOnly img m) :
    Report.Word m (physical va) n x := h.2 ▸ ro h.1

alias chain := M0.Early.run_chain

variable {r : RegMap} {st : Bytes} {rest : Memory}

theorem load {i : Site} {ops : List Site} {pc : PAddr}
    (op : Load) (d rs : BitVec 5) (k : BitVec 12) (va npc : PAddr)
    {x : BitVec (8*op.width)} (word : Report.Word (Node.Cpus.memory st rest) (physical va) op.width x)
    (he : effective r rs k = va := by first | cases ‹LogFrame› <;> kernel_rfl | cases ‹LogSite› <;> kernel_rfl | kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load op d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (hl : legal va op.width Allocation.imageBank = true := by first | decide +kernel | cases ‹LogFrame› <;> decide +kernel | cases ‹LogSite› <;> decide +kernel)
    (reg : d ≠ 0 := by decide +kernel) :
    Early.run pc (frame r st rest) (i :: ops) Allocation.imageBank =
      Early.run npc (frame (r.set d (op.extend x)) st rest) ops Allocation.imageBank := by
  rw [Early.run,ite_eq_left hp,ha,hn]
  have step := Allocation.load (op := op) (pc := i.pc) (npc := npc)
    (r := r) (rs := rs) (k := k) he rfl hl word reg
  change Act.run i.pc npc (frame r st rest) _ _ = some (npc,frame _ st rest) at step
  rw [step,Option.bind_some]

end M0.Runtime.Format
