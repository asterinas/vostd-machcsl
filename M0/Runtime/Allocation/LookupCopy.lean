import M0.Code.Advance
import M0.Runtime.Allocation.LookupPop

/-! Once memcmp agrees, copy the property into the caller's result
slot and return. The callee may not change any other caller bytes. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def store (st : Bytes) (out : Nat) (name size raw len : PAddr) :=
  let t := write st out 8 name
  let t := write t (out+8) 8 size
  let t := write t (out+16) 8 raw
  write t (out+24) 8 len

def Outside (st t : Bytes) (off out : Nat) := ∀ j, off+192 ≤ j →
  (j < out ∨ out+32 ≤ j) → t j = st j

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {u : RegMap} {s : Bytes} {key : Fdt.Name}

theorem copy (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (dest : r.get 10 = addr out) (m : Memory) {p n : PAddr}
    (ptr : read st (off+96) 8 = p) (len : read st (off+104) 8 = n) :
    program.run c.bank copyPC (frame u st m) 1 =
      some (popPC,frame ((u.set 10 p).set 11 n) (store st out (u.get 19) (u.get 9) p n) m) ∧
      Regs r ((u.set 10 p).set 11 n) off := by
  have hi : 0x3ee8 ≤ Runtime.Stack.size := by decide +kernel
  have before := l.before
  have fits := l.fits
  have al : (off+96)%8 = 0 := by have := l.aligned; omega
  have output := h.out.trans dest
  refine ⟨?_,⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩⟩
  rw [one Blocks.cpuProperty_at94]
  simp only [sites,Blocks.cpuProperty_at94,basic,Option.getD_some]
  rw [loadSlot c 20 10 (off+96) 0 (rv_next% copyPC [1]) p h.buf al (by omega) ptr,
      loadSlot c 20 11 (off+96) 8 (rv_next% copyPC [2]) n (by exact h.buf) al (by omega) len,
      Ascii.saveAt c 8 19 out 0 (rv_next% copyPC [3]) (by exact output) l.target (by omega),
      Ascii.saveAt c 8 9 out 8 (rv_next% copyPC [4]) (by exact output) l.target (by omega),
      Ascii.saveAt c 8 10 out 16 (rv_next% copyPC [5]) (by exact output) l.target (by omega),
      Ascii.saveAt c 8 11 out 24 (rv_next% copyPC [6]) (by exact output) l.target (by omega)]
  rfl

theorem storeAway (st : Bytes) (out : Nat) (name size raw len : PAddr)
    {k : Nat} (away : k < out ∨ out+32 ≤ k) : store st out name size raw len k = st k := by
  unfold store
  repeat' rw [write,ite_eq_right (by omega)]

theorem storeSlots (l : Layout off out) (h : Slots r st off) (name size raw len : PAddr) :
    Slots r (store st out name size raw len) off := by
  have := l.slot
  exact h.keep fun _ _ _ => storeAway _ _ _ _ _ _ (by omega)

theorem stored (st : Bytes) (out : Nat) (pa : PAddr) (dt : File) (j : Nat) (key : Fdt.Name) :
    Parsed (store st out (keyVA pa dt (keyOff dt j)) (Node.Name.index key.length)
      (Node.Property.address pa dt (j+12)) (Node.Name.index (Node.Property.count dt j))) out pa dt j key := by
  constructor <;> simp (disch := omega) only [store,Node.read_write,Node.read_other]

theorem finish (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (dest : r.get 10 = addr out) (m : Memory) (top : r.get 2 = addr (off+192))
    (even : (r.get 1).toNat % 2 = 0) (data : StackData r st s off)
    (fields : Parsed s (off+80) pa dt j key) (name : u.get 19 = keyVA pa dt (keyOff dt j))
    (size : r.get 13 = Node.Name.index key.length) :
    ∃ t q, program.run c.bank copyPC (frame u s m) 2 = some (r.get 1,frame t q m) ∧
      Returned r t ∧ Parsed q out pa dt j key ∧ Outside st q off out := by
  obtain ⟨move,h'⟩ := copy c l h dest m fields.raw fields.len
  rw [name,h.len,size] at move
  obtain ⟨ret,post⟩ := pop c l h' m (storeSlots l data.toSlots (keyVA pa dt (keyOff dt j)) (Node.Name.index key.length)
    (Node.Property.address pa dt (j+12)) (Node.Name.index (Node.Property.count dt j))) top even
  exact ⟨_,_,Program.chain move ret,post,stored _ _ _ _ _ _,
    fun k hk away => (storeAway _ _ _ _ _ _ away).trans (data.stable k hk)⟩

end M0.Runtime.Allocation.Processors.Lookup
