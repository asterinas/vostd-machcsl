import M0.Certificates.Family.Queries.SkipReturn.NameSize

/-! Advance the name pointer, saturating subtraction of the remaining length, and both stores. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {caller : Value}

private def spendCode := rv_sites% KA.snapshot [spend,property]

private theorem compare {i : Site} {tail : List Site} {pc : PAddr} {r : Regs}
    (ok : r.integer (.sltu 19 10) = some (.lit 0))
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .alu 11 (.sltu 19 10) := by kernel_rfl) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set 11 (.lit 0),cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,ok]
  rfl

/-- The taken length guard prevents saturation in the SUB/SLTU/AND
sequence. Both words of the cursor are committed before the property test. -/
theorem consumeName (h : SkipEnter.Parent s sp cur caller) (frame : Frame d sp cur)
    (ptr : s.regs.get 18 = .ptr (addr j)) (left : s.regs.get 19 = .lit (addr len))
    (width : s.regs.get 10 = .lit (addr k)) (room : k+4 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d spend s = some (property,t) ∧
      SkipEnter.Parent t sp cur caller ∧ t.regs.get 10 = .lit (addr (len-k)) ∧
      t.cells = saved s.cells cur (addr (j+k)) (addr (len-k)) := by
  have lo : (addr len).toNat = len := by rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have hi : (addr (len-k)).toNat = len-k := by
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have less : (addr len).ult (addr (len-k)) = false := by
    rw [BitVec.ult,lo,hi]
    exact decide_eq_false (by omega)
  have enough : bcond .BLTU (addr (len-k)) 4 = false := by
    change (addr (len-k)).ult 4 = false
    rw [BitVec.ult,hi]
    exact decide_eq_false (show ¬len-k < 4 by omega)
  have sub : addr len - addr k = addr (len-k) := by
    apply BitVec.eq_of_toNat_eq
    have hk : (addr k).toNat = k := by rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by change (addr k).toNat ≤ _; rw [lo,hk]; omega),lo,hk,hi]
  cases s with
  | mk r cs =>
    let a := r.set 18 (.ptr (addr (j+k)))
    let b := a.set 10 (.lit (addr (len-k)))
    let e := (b.set 11 (.lit 0)).set 11 (.lit (-1))
    let t := (e.set 10 (.lit (addr (len-k)))).set 11 (.lit 4)
    have inPtr : r.get 18 = .ptr (addr j) := ptr
    have count : r.get 10 = .lit (addr k) := width
    have rem : r.get 19 = .lit (addr len) := left
    have plus (pc npc : PAddr) : r.core pc npc (.simple (.add 18 18 10)) =
        Regs.write npc r 18 (some (.ptr (addr (j+k)))) := by
      rw [Regs.core,Regs.simple,inPtr,count,Value.add]
      rw [addr,addr,addr,BitVec.ofNat_add]
    have minus (pc npc : PAddr) : a.core pc npc (.simple (.sub 10 19 10)) =
        Regs.write npc a 10 (some (.lit (addr (len-k)))) := by
      rw [Regs.core,Regs.simple,show a.get 19 = .lit (addr len) from rem,
        show a.get 10 = .lit (addr k) from count,Value.sub,sub]
    have cmp : b.integer (.sltu 19 10) = some (.lit 0) := by
      rw [Regs.integer,show b.get 19 = .lit (addr len) from rem,
        show b.get 10 = .lit (addr (len-k)) from rfl,Value.sltu,less]
      rfl
    have band (pc npc : PAddr) : e.core pc npc (.simple (.and 10 10 11)) =
        Regs.write npc e 10 (some (.lit (addr (len-k)))) := by
      rw [Regs.core,Regs.simple,show e.get 10 = .lit (addr (len-k)) from rfl,
        show e.get 11 = .lit (BitVec.allOnes 64) from rfl,Value.band,BitVec.and_allOnes]
    have cursor : t.get 8 = .lit cur := h.cursor
    refine ⟨⟨t,saved cs cur (addr (j+k)) (addr (len-k))⟩,?_,⟨h.stack,h.cursor,h.arg⟩,rfl,rfl⟩
    change Family.sites mask d spend ⟨r,cs⟩ spendCode = _
    unfold spendCode
    rw [assign (.simple (.add 18 18 10)) 18 (.ptr (addr (j+k))) (plus _ _),
      assign (.simple (.sub 10 19 10)) 10 (.lit (addr (len-k))) (minus _ _),
      compare cmp,assign (.simple (.addi 11 11 0xfff)) 11 (.lit (-1)),
      assign (.simple (.and 10 10 11)) 10 (.lit (addr (len-k))) (band _ _),
      assign (.simple (.addi 11 0 4)) 11 (.lit 4)]
    let last := rv_sites% KA.snapshot [rv_pc% KA.skipNode [73],property]
    change Family.sites mask d (rv_pc% KA.skipNode [73]) ⟨t,cs⟩ last = _
    unfold last
    rw [storeStep .sd 8 18 0 (.ptr (addr (j+k))) frame.pointer (by rw [cursor]; rfl) rfl,
      storeStep .sd 8 10 8 (.lit (addr (len-k))) frame.length (by rw [cursor]; rfl) rfl]
    change some ((if bcond .BLTU (addr (len-k)) 4 then (rv_pc% KA.skipNode [75])+440
      else property),Model.mk t (saved cs cur (addr (j+k)) (addr (len-k)))) = _
    rw [enough]; rfl

end M0.Runtime.Reloc.Family.Queries.SkipReturn
