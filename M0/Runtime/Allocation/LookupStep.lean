import M0.Code.Advance
import M0.Runtime.Allocation.LookupTag

/-! One iteration decodes and validates a full property. Keep the
caller's state while advancing the slice by the tag and padded length. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def call (u : RegMap) (off : Nat) :=
  let s := ((u.set 12 KA.deviceTree).set 10 (addr (off+80))).set 11 (addr off)
  (s.set 1 ((rv_next% callPC [3])-0x2000)).set 1 afterPC

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {s t : Bytes} {u v : RegMap} {key : Fdt.Name}

theorem Layout.prop (h : Layout off out) : Node.Property.Layout (off-64) (off+80) off := by
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  obtain ⟨low,al,before,_⟩ := h
  constructor <;> omega

theorem Regs.tagged (h : Regs r u off) (p : PAddr) (tok := 3) : Regs r (Lookup.tagged u p tok) off :=
  ⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩

theorem Regs.call (h : Regs r u off) : Regs r (Lookup.call u off) off :=
  ⟨h.sp,h.gp,h.tp,h.out,h.len,h.key,h.buf,h.four,h.nop,h.seven,h.prop,h.high⟩

theorem Regs.returned (h : Regs r u off) (post : Returned u v) : Regs r v off :=
  ⟨post.sp.trans h.sp,post.gp.trans h.gp,post.tp.trans h.tp,post.s0.trans h.out,
    post.s1.trans h.len,post.s2.trans h.key,(post.saved 20 (by decide) (by decide)).trans h.buf,
    (post.saved 21 (by decide) (by decide)).trans h.four,(post.saved 22 (by decide) (by decide)).trans h.nop,
    (post.saved 23 (by decide) (by decide)).trans h.seven,(post.saved 24 (by decide) (by decide)).trans h.prop,
    (post.saved 25 (by decide) (by decide)).trans h.high.1,(post.saved 26 (by decide) (by decide)).trans h.high.2.1,
    (post.saved 27 (by decide) (by decide)).trans h.high.2.2⟩

theorem StackData.advance (h : StackData r st s off) (layout : Layout off out)
    (k : Kept s t (off-64) (off+80) off) : StackData r st t off := by
  have := layout.low
  refine ⟨h.toSlots.keep (fun i hi _ => k i (by omega) (by omega) (by omega)),?_,
    (k _ (by omega) (by omega) (by omega)).trans h.flag,fun i hi =>
      (k i (by omega) (by omega) (by omega)).trans (h.stable i hi)⟩
  exact (Allocation.read_ext _ _ _ _ (fun i hi => k _ (by omega) (by omega) (by omega))).trans h.owner

theorem invoke (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (data : StackData r st s off) (m : Memory) :
    program.run c.bank callPC (frame u s m) 1 =
      some (KA.nodeProperty,frame (call u off) s m) ∧ Call (call u off) (off-64) (off+80) off := by
  have before := l.before
  have low := l.low
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  refine ⟨?_,⟨?_,rfl,rfl,rfl,?_⟩⟩
  · have e : applyWord (· + ·) (u.get 2) 80 = addr (off+80) := by
      rw [applyWord_eq,h.sp]
      exact Runtime.Stack.plus off 80
    have sp : applyWord (· + ·) 0#64 (u.get 2) = addr off := by
      rw [applyWord_eq,h.sp,BitVec.zero_add]
    rw [one Blocks.cpuProperty_at60]
    simp only [sites,Blocks.cpuProperty_at60,basic,Option.getD_some]
    rw [Ascii.restoreAt c 12 off 32 (rv_next% callPC [1]) KA.deviceTree h.sp l.aligned (by omega) data.owner,
        Runtime.Stack.core (rv_next% callPC [2]) 10 (applyWord (· + ·) (u.get 2) 80),e,
        Runtime.Stack.core (rv_next% callPC [3]) 11 (applyWord (· + ·) 0#64 (u.get 2)),sp]
    rfl
  · rw [Nat.sub_add_cancel (by omega)]
    exact h.sp
  change afterPC.toNat % 2 = 0
  decide +kernel

theorem step (initial : Bool) (c : Runtime.Stack.Context) (reader : Reader c.bank m pa dt)
    (l : Layout off out) (h : Regs r u off) (data : StackData r st s off)
    (cursor : Slice s off pa dt j) (len : u.get 10 = Node.Property.available dt j)
    (item : Item dt j key) (text : Ascii.Text c.bank m (keyVA pa dt (keyOff dt j)) key.length) :
    ∃ blocks v t, program.run c.bank (cursorPC initial)
        (frame (cursorRegs u (Node.Property.address pa dt j) initial) s m) blocks = some (afterPC,frame v t m) ∧
      Regs r v off ∧ StackData r st t off ∧ Slice t off pa dt (afterItem dt j) ∧
      Parsed t (off+80) pa dt j key := by
  have room := item.fits
  unfold afterItem at room
  have hdr := reader.tag (by omega) item.tag (by decide) s
  obtain ⟨_,dec⟩ := decode c l h cursor.ptr (by rw [len,available_eq reader]; omega)
    hdr (by decide) initial
  have chk := property h (Node.Property.address pa dt j) c.bank s m
  have regs := h.tagged (Node.Property.address pa dt j)
  obtain ⟨arg,ok⟩ := invoke c l regs data m
  obtain ⟨k,v,t,run,post,after',output,keep⟩ := Node.Property.run c reader l.prop ok cursor item text
  exact ⟨_,v,t,Program.chain dec (Program.chain chk (Program.chain arg run)),
    regs.call.returned post,data.advance l keep,after',output⟩

end M0.Runtime.Allocation.Processors.Lookup
