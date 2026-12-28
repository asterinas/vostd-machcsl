import M0.Runtime.Format.Path

/-! Basic steps used by the formatting path and data obligations for
the linked log record. Loads still require ownership in the live state. -/
namespace M0.Runtime.Format
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

def formatString := KA.roStart + 0xaec
def vtable := KA.roStart + 0x3798
def levelSizes := KA.roStart + 0x108
def levelNames := KA.roStart + 0x49b8
def infoText := KA.roStart + 0x3cbc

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

theorem chain {pc mid dest : PAddr} {s t u : State} {xs ys : List Site}
    {bank : RamBank} (left : Early.run pc s xs bank = some (mid,t))
    (right : Early.run mid t ys bank = some (dest,u)) :
    Early.run pc s (xs ++ ys) bank = some (dest,u) := by
  induction xs generalizing pc s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj left)
    exact right
  | cons x xs ih =>
    rw [List.cons_append,Early.run]
    rw [Early.run] at left
    split at left
    · rename_i eq
      rw [ite_eq_left eq]
      obtain ⟨⟨q,v⟩,one,more⟩ := Option.bind_eq_some_iff.mp left
      exact Option.bind_eq_some_iff.mpr ⟨(q,v),one,ih more⟩
    contradiction

variable {r : RegMap} {st : Bytes} {rest : Memory}

theorem load {i : Site} {ops : List Site} {pc : PAddr}
    (op : Load) (d rs : BitVec 5) (k : BitVec 12) (va npc : PAddr)
    {x : BitVec (8*op.width)} (word : Report.Word (Node.Cpus.memory st rest) (physical va) op.width x)
    (he : effective r rs k = va := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl) (ha : i.act = .load op d rs k := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (hl : legal va op.width Allocation.imageBank = true := by decide +kernel)
    (reg : d ≠ 0 := by decide +kernel) :
    Early.run pc (frame r st rest) (i :: ops) Allocation.imageBank =
      Early.run npc (frame (r.set d (op.extend x)) st rest) ops Allocation.imageBank := by
  rw [Early.run,ite_eq_left hp,ha,hn]
  have step := Allocation.load (op := op) (pc := i.pc) (npc := npc)
    (r := r) (rs := rs) (k := k) he rfl hl word reg
  change Act.run i.pc npc (frame r st rest) _ _ = some (npc,frame _ st rest) at step
  rw [step,Option.bind_some]

end M0.Runtime.Format
