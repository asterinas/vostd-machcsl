import M0.Code.Advance
import M0.Runtime.Allocation.LookupStep

/-! The CPU property iterator skips FDT_NOP inside its tag-loading loop.
The remaining slice must contain another complete tag after each NOP. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

variable {r u : RegMap} {st s : Bytes} {m : Memory} {off out j : Nat} {pa : PAddr} {dt : File}

theorem advanceNop (initial : Bool) (c : Runtime.Stack.Context) (reader : Reader c.bank m pa dt)
    (l : Layout off out) (h : Regs r u off) (data : StackData r st s off)
    (cursor : Slice s off pa dt j) (len : u.get 10 = Node.Property.available dt j)
    (room : j+8 ≤ Fdt.word dt 36) (tok : token dt j = 4) :
    ∃ blocks v t, program.run c.bank (cursorPC initial)
        (frame (cursorRegs u (Node.Property.address pa dt j) initial) s m) blocks =
      some (resumePC,frame (head v (Node.Property.address pa dt (j+4))) t m) ∧
      Regs r v off ∧ StackData r st t off ∧ Slice t off pa dt (j+4) ∧
      v.get 10 = Node.Property.available dt (j+4) := by
  let p := Node.Property.address pa dt j
  let a := Node.Property.address pa dt (j+4)
  let left := Node.Property.available dt (j+4)
  let prev := Node.Property.available dt j
  let w := tagged u p 4
  let v := (w.set 12 left).set 10 left
  let t := write (write s off 8 a) (off+8) 8 left
  have hdr := reader.tag (by omega) tok (by decide) s
  obtain ⟨_,dec⟩ := decode c l h cursor.ptr (by rw [len,available_eq reader]; omega)
    hdr (by decide) initial
  have add : p + 4 = a := addr_add pa dt j 4
  have plus : left + 4 = prev := by
    unfold left prev Node.Property.available Node.Name.index
    rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    congr 1
    omega
  have reset : w.get 10 + (-4) = prev := by
    change u.get 10 + 4 + (-4) = prev
    rw [← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel,len]
  have shrink : w.get 10 + (-8) = left := by
    rw [show (-8 : BitVec 64) = -4 + -4 by decide,← BitVec.add_assoc,reset,← plus,
      ← BitVec.sub_eq_add_neg,BitVec.add_sub_cancel]
  have old : (w.set 12 left).get 10 = w.get 10 := rfl
  have ptr : ((w.set 12 left).set 10 prev).get 11 = a := add
  have eq : head v a = ((w.set 12 left).set 10 prev).set 11 (a+4) := by
    have vl : v.get 10 = left := rfl
    unfold head
    rw [vl,plus]
    funext d
    simp only [v,RegMap.set]
    repeat' first | rfl | split
  let d := ((w.set 12 left).set 10 prev).set 11 (a+4)
  have cond : bcond .BLT (d.get 23) (d.get 10) = true := by
    change bcond .BLT (u.get 23) prev = true
    rw [h.seven]
    have small : Fdt.word dt 36 < 2^32 := by rw [← Four.word]; exact BitVec.isLt _
    simp only [bcond,BitVec.slt,decide_eq_true_eq,BitVec.toInt_eq_toNat_cond]
    rw [show (7 : BitVec 64).toNat = 7 by decide,show prev.toNat = _ from available_eq reader j]
    omega
  have more : program.run c.bank nopPC (frame w s m) 1 = some (resumePC,frame (head v a) t m) := by
    have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
    have before := l.before
    have sp : ((w.set 12 left).set 10 prev).get 2 = addr off := h.sp
    rw [one Blocks.cpuProperty_at52]
    simp only [sites,Blocks.cpuProperty_at52,basic,Option.getD_some]
    rw [Runtime.Stack.core (rv_next% nopPC [1]) 12 (applyWord (· + ·) (w.get 10) (-8)),applyWord_eq,shrink,
      Runtime.Stack.core (rv_next% nopPC [2]) 10 (applyWord (· + ·) ((w.set 12 left).get 10) (-4)),
      applyWord_eq,old,reset,
      Ascii.saveAt c 2 11 off 0 (rv_next% nopPC [3]) sp l.aligned (by omega),
      Ascii.saveAt c 2 12 off 8 (rv_next% nopPC [4]) sp l.aligned (by omega),
      Runtime.Stack.core (rv_next% nopPC [5]) 11 (applyWord (· + ·) (((w.set 12 left).set 10 prev).get 11) 4),
      applyWord_eq,ptr,eq,
      Runtime.Stack.branch .BLT 23 10 0x1fd4 true resumePC cond]
    rfl
  have stable : ∀ k, off+16 ≤ k → t k = s k := by
    intro k hk
    unfold t
    rw [write,ite_eq_right (by omega),write,ite_eq_right (by omega)]
  refine ⟨_,v,t,Program.chain dec more,?_,?_,?_,rfl⟩
  · exact ⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩
  · refine ⟨data.toSlots.keep (fun i hi _ => stable i (by omega)),?_,
      (stable _ (by omega)).trans data.flag,fun i hi => (stable i (by omega)).trans (data.stable i hi)⟩
    simp (disch := omega) only [t,Node.read_other,data.owner]
  · constructor <;> simp (disch := omega) only [t,Node.read_other,Node.read_write] <;> rfl

end M0.Runtime.Allocation.Processors.Lookup
