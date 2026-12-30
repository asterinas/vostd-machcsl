import M0.Certificates.Family.Queries.Entry

/-! nodeFind branches back into a block on successive FDT_NOP tokens.
The loop header is already one of the verified rows. -/
namespace M0.Runtime.Reloc.Nop
open MachCSL M0.Early M0.Bare M0.Mapped

def restart := rv_pc% KA.nodeFind [362]
def readToken := rv_pc% KA.nodeFind [363]
def test := rv_sites% KA.snapshot [restart,readToken]
def extra := Replay.basic restart test
def extended := program.addEntry extra

theorem covered : ∀ x ∈ extra.rows, x ∈ program.rows := by
  have first : program.lookup (rv_pc% KA.nodeFind [360]) = some Blocks.nodeFind_at360 := by
    kernel_rfl
  intro x hx
  apply (Replay.Program.selected first).2 x
  exact List.mem_of_mem_drop (show x ∈ Blocks.nodeFind_at360.rows.drop 2 from hx)

/-- Only these two entries are needed, whether the new key comes from
a local overlay or a regenerated shared table. -/
structure Dispatch (table : Replay.Program) : Prop where
  head : table.lookup restart = some extra
  body : table.lookup readToken = some Blocks.nodeFind_at363

theorem dispatch : Dispatch extended := ⟨by kernel_rfl,by kernel_rfl⟩

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

variable [Stack.Window] {table : Replay.Program} {d : Data} {p n : PAddr} {cs : Cells}

/-- A big-endian FDT_NOP assembled in a little-endian register. -/
def mark : PAddr := 0x04000000

def cursor (r : Regs) (cs : Cells) (p n : PAddr) : Model :=
  ⟨(((r.set 10 (.lit n)).set 11 (.ptr p)).set 12 (.lit mark)).set 13 (.lit 7),cs⟩

def scratch (r : Regs) : Regs :=
  (((r.set 14 (.lit mark)).set 15 (.lit mark)).set 16 (.lit mark)).set 17 (.lit 0)

def token (d : Data) (cs : Cells) (p : PAddr) : Prop :=
  fetch d cs .lbu (.ptr (p+1)) = some (.lit 0) ∧
  fetch d cs .lbu (.ptr (p+2)) = some (.lit 0) ∧
  fetch d cs .lb (.ptr (p+3)) = some (.lit 4) ∧
  fetch d cs .lbu (.ptr (p+0)) = some (.lit 0)

private theorem enter (tableOK : Dispatch table) (r : Regs) (ok : bcond .BGE 7 n = false) :
    step table d restart (cursor r cs p n) = some (readToken,cursor r cs p n) := by
  rw [step,tableOK.head]
  change some ((if bcond .BGE 7 n then restart+56 else readToken),cursor r cs p n) = _
  rw [ok]
  rfl

private theorem byteStep {i : Site} {tail : List Site} {pc : PAddr} {r : Regs}
    (op : Load) (rd : BitVec 5) (off : BitVec 12) (x : Value)
    (h : fetch d cs op (.ptr (p + off.signExtend 64)) = some x)
    (ptr : r.get 11 = .ptr p := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load op rd 11 off := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    sites d pc ⟨r,cs⟩ (i::tail) =
      sites d (i.row.npc i.pc) ⟨r.set rd x,cs⟩ tail := by
  rw [sites,ite_eq_left hp,kind]
  have stepOk : act d i.pc (i.row.npc i.pc) ⟨r,cs⟩ (.load op rd 11 off) =
      some (i.row.npc i.pc,⟨r.set rd x,cs⟩) := by
    rw [act,ite_eq_left nz,ptr]
    change (fetch d cs op (.ptr (p + off.signExtend 64))).bind
      (fun v => some (i.row.npc i.pc,Model.mk (r.set rd v) cs)) = _
    rw [h]
    rfl
  rw [stepOk]
  rfl

private theorem addStep {i : Site} {tail : List Site} {pc : PAddr} {r : Regs}
    (rd : BitVec 5) (off : BitVec 12) (x : Value)
    (add : (r.get rd).add (.lit (off.signExtend 64)) = some x := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .core (.simple (.addi rd rd off)) := by kernel_rfl)
    (nz : rd ≠ 0 := by decide +kernel) :
    sites d pc ⟨r,cs⟩ (i::tail) =
      sites d (i.row.npc i.pc) ⟨r.set rd x,cs⟩ tail := by
  rw [sites,ite_eq_left hp,kind]
  simp only [act,Regs.core,Regs.simple,Regs.write,ite_eq_left nz,add,Option.bind_some,
    Value.force_eq,Option.map_some]

private def packed (r : Regs) (p n : PAddr) (cs : Cells) : Regs :=
  let a := ((((cursor r cs p n).regs.set 14 (.lit 0)).set 15 (.lit 0)).set 16 (.lit 4)).set 17 (.lit 0)
  let b := ((a.set 14 (.lit 0)).set 15 (.lit 0)).set 16 (.lit mark)
  ((b.set 14 (.lit 0)).set 15 (.lit mark)).set 14 (.lit mark)

private def commitPC := rv_pc% KA.nodeFind [373]
private def suffixCode := rv_sites% KA.snapshot [commitPC,rv_pc% KA.nodeFind [376]]

private theorem commit (r : Regs) :
    sites d commitPC ⟨packed r p n cs,cs⟩ suffixCode =
      some (restart,cursor (scratch r) cs (p+4) (n+(-4))) := by
  unfold suffixCode
  rw [addStep 11 4 (.ptr (p+4)),addStep 10 0xffc (.lit (n+(-4)))]
  let out := ((packed r p n cs).set 11 (.ptr (p+4))).set 10 (.lit (n+(-4)))
  change some (restart,Model.mk out cs) = _
  have registers : out = (cursor (scratch r) cs (p+4) (n+(-4))).regs := by
    funext j
    simp [out,packed,cursor,scratch,Regs.set]
    by_cases h10 : j = 10#5
    · simp [h10]
    by_cases h11 : j = 11#5
    · simp [h11]
    by_cases h12 : j = 12#5
    · simp [h12]
    by_cases h13 : j = 13#5
    · simp [h13]
    by_cases h14 : j = 14#5
    · simp [h14]
    by_cases h15 : j = 15#5
    · simp [h15]
    by_cases h16 : j = 16#5
    · simp [h16]
    by_cases h17 : j = 17#5
    · simp [h17]
    simp only [h10,h11,h12,h13,h14,h15,h16,h17,ite_false]
  rw [registers]
  rfl

private def bodyCode := rv_sites% KA.snapshot [readToken,rv_pc% KA.nodeFind [376]]

private theorem consume (tableOK : Dispatch table) (r : Regs) (h : token d cs p) :
    step table d readToken (cursor r cs p n) =
      some (restart,cursor (scratch r) cs (p+4) (n+(-4))) := by
  rw [step,tableOK.body]
  change sites d readToken ⟨(cursor r cs p n).regs,cs⟩ bodyCode = _
  unfold bodyCode
  rw [byteStep .lbu 14 1 (.lit 0) h.1,byteStep .lbu 15 2 (.lit 0) h.2.1,
    byteStep .lb 16 3 (.lit 4) h.2.2.1,byteStep .lbu 17 0 (.lit 0) h.2.2.2]
  exact commit r

def pos (p : PAddr) (i : Nat) := p + BitVec.ofNat 64 (4 * i)
def left (n : PAddr) (i : Nat) := n - BitVec.ofNat 64 (4 * i)
def after (r : Regs) (i : Nat) := if i = 0 then r else scratch r

omit [Stack.Window] in
theorem room {k : Nat} (len : 4 * k + 4 ≤ n.toNat) (top : n.toNat < 2^63) (i : Nat) (hi : i < k) :
    bcond .BGE 7 (left n i) = false := by
  have small : (BitVec.ofNat 64 (4 * i)).toNat = 4 * i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have rest : (left n i).toNat = n.toNat - 4 * i := by
    rw [left,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,small]; omega),small]
  have lt : (7 : PAddr).slt (left n i) = true := by
    rw [BitVec.slt_iff_toInt_lt]
    change 7 < (left n i).toInt
    rw [BitVec.toInt_eq_toNat_cond,rest]
    split <;> omega
  rw [bcond,lt]
  rfl

/-- Two checked blocks per token for any count, including zero.
Only the four scratch registers and the two cursor words can change. -/
theorem loop (tableOK : Dispatch table) (r : Regs) (k : Nat)
    (enough : ∀ i < k, bcond .BGE 7 (left n i) = false)
    (bytes : ∀ i < k, token d cs (pos p i)) :
    run table d restart (cursor r cs p n) (2 * k) =
      some (restart,cursor (after r k) cs (pos p k) (left n k)) := by
  induction k with
  | zero => simp [run,after,left,pos]
  | succ k ih =>
    rw [Nat.mul_succ]
    refine Entry.append (ih (fun i h => enough i (by omega)) (fun i h => bytes i (by omega))) ?_
    rw [run,enter tableOK _ (enough k (by omega)),Option.bind_some,
      run,consume tableOK _ (bytes k (by omega)),Option.bind_some,run]
    have old : scratch (after r k) = after r (k+1) := by
      simp only [after,Nat.succ_ne_zero,ite_false]
      split
      · rfl
      funext j
      simp only [scratch,Regs.set]
      repeat' (split; · rfl)
      rfl
    have stepP : pos p (k+1) = pos p k + 4 := by
      rw [pos,pos,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    have stepN : left n (k+1) = left n k + (-4) := by
      rw [left,left,Nat.mul_succ,BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_eq_add_neg (_ - _)]
      rfl
    rw [old,stepP,stepN]

/-- A compact, executable precondition for a whole run. The equality
tests every incoming register, including scratch values that can differ
for the first iteration. The byte checks cover all four loads. -/
def valid (d : Data) (q : Cut) (p n : PAddr) (k : Nat) : Prop :=
  q.pc = restart ∧
    Cut.freeze restart q.model = Cut.freeze restart (cursor q.model.regs q.cells p n) ∧
    ∀ i : Fin k, bcond .BGE 7 (left n i) = false ∧ token d q.cells (pos p i)

def skip (q : Cut) (p n : PAddr) (k : Nat) :=
  Cut.freeze restart (cursor (after q.model.regs k) q.cells (pos p k) (left n k))

theorem skip_ok (tableOK : Dispatch table) {q : Cut} {k : Nat} (h : valid d q p n k) :
    run table d q.pc q.model (2 * k) = some ((skip q p n k).pc,(skip q p n k).model) := by
  obtain ⟨pc,initial,ok⟩ := h
  have start := congrArg Cut.model initial
  rw [Cut.thaw,Cut.thaw] at start
  have path := loop tableOK q.model.regs k (fun i hi => (ok ⟨i,hi⟩).1) (fun i hi => (ok ⟨i,hi⟩).2)
  rw [← start] at path
  rw [pc,skip,Cut.thaw]
  exact path

end M0.Runtime.Reloc.Nop
