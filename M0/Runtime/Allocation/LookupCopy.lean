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
  rw [one Blocks.b619]
  simp only [sites,Blocks.b619,basic,Option.getD_some]
  rw [loadSlot c 20 10 (off+96) 0 (copyPC+4) p h.buf al (by omega) ptr,
      loadSlot c 20 11 (off+96) 8 (copyPC+8) n (by exact h.buf) al (by omega) len,
      Ascii.saveAt c 8 19 out 0 (copyPC+12) (by exact output) l.target (by omega),
      Ascii.saveAt c 8 9 out 8 (copyPC+14) (by exact output) l.target (by omega),
      Ascii.saveAt c 8 10 out 16 (copyPC+16) (by exact output) l.target (by omega),
      Ascii.saveAt c 8 11 out 24 (copyPC+18) (by exact output) l.target (by omega)]
  rfl

theorem storeAway (st : Bytes) (out : Nat) (name size raw len : PAddr)
    {k : Nat} (away : k < out ∨ out+32 ≤ k) : store st out name size raw len k = st k := by
  unfold store
  repeat' rw [write,ite_eq_right (by omega)]

theorem storeSlots (l : Layout off out) (h : Slots r st off) (name size raw len : PAddr) :
    Slots r (store st out name size raw len) off := by
  have eq (k : Nat) (ok : k + 8 ≤ 192) :
      read (store st out name size raw len) (off+k) 8 = read st (off+k) 8 := by
    have := l.slot
    exact Allocation.read_ext _ _ _ _ fun j hj => storeAway _ _ _ _ _ _ (by omega)
  exact ⟨(eq 184 (by decide)).trans h.r1,
    (eq 176 (by decide)).trans h.r8,
    (eq 168 (by decide)).trans h.r9,
    (eq 160 (by decide)).trans h.r18,
    (eq 152 (by decide)).trans h.r19,
    (eq 144 (by decide)).trans h.r20,
    (eq 136 (by decide)).trans h.r21,
    (eq 128 (by decide)).trans h.r22,
    (eq 120 (by decide)).trans h.r23,
    (eq 112 (by decide)).trans h.r24⟩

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
