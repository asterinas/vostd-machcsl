import M0.Runtime.Allocation.LookupRead

/-! The mutable slice and its stop flag are below the saved registers.
The first zero-length check is discharged by the existence of a
complete property header in the structure block. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def pack (r : RegMap) (st : Bytes) (off : Nat) :=
  let st := write st (off+0) 8 (r.get 12)
  let st := write st (off+8) 8 (r.get 10)
  let st := write st (off+16) 8 (r.get 13)
  let st := write st (off+24) 8 (r.get 14)
  let st := write st (off+32) 8 (r.get 15)
  let st := write st (off+40) 8 (r.get 12)
  let st := write st (off+48) 8 (r.get 10)
  let st := write st (off+56) 8 (r.get 16)
  let st := write st (off+64) 8 (r.get 11)
  write st (off+72) 1 0

def entryPC := rv_pc% KA.cpuProperty [32]
def loopPC := rv_pc% KA.cpuProperty [37]

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

theorem byteSlot {a : Nat} (s : Runtime.Stack.Slot a) :
    legal (addr a) 1 Runtime.Stack.localBank = true ∧
    (Span.mk Runtime.Stack.base Runtime.Stack.size (fun _ => 0)).covers (physical (addr a)) 1 = true := by
  obtain ⟨l,c,_⟩ := s
  simp only [legal,Span.covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,RamBank.contains] at l c ⊢
  exact ⟨⟨⟨⟨l.1.1.1,by omega⟩,by omega⟩,l.2.1,by omega⟩,c.1,by omega⟩

theorem saveNode (c : Runtime.Stack.Context) (layout : Layout off out)
    (st : Bytes) (m : Memory) (sp : r.get 2 = addr off) (len : r.get 10 ≠ 0) :
    Early.run (rv_pc% KA.cpuProperty [21]) (frame r st m) (nextSites 21) c.bank =
      some (entryPC,frame r (pack r st off) m) := by
  have before := layout.before
  have al := layout.aligned
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have slot := Runtime.Stack.slot (off+72) (by omega) (by omega)
  have sb := byteSlot slot
  have e : effective r 2 72 = addr (off+72) := by
    rw [effective,sp]
    exact Runtime.Stack.plus off 72
  have cond : bcond .BEQ (r.get 10) (r.get 0) = false := beq_eq_false_iff_ne.mpr len
  simp only [nextSites,sites,Blocks.cpuProperty_at0,basic,Option.getD_some,List.drop_succ_cons,List.drop_zero]
  rw [Ascii.saveAt c 2 12 off 0 (rv_pc% KA.cpuProperty [22]) sp al (by omega),
      Ascii.saveAt c 2 10 off 8 (rv_pc% KA.cpuProperty [23]) sp al (by omega),
      Ascii.saveAt c 2 13 off 16 (rv_pc% KA.cpuProperty [24]) sp al (by omega),
      Ascii.saveAt c 2 14 off 24 (rv_pc% KA.cpuProperty [25]) sp al (by omega),
      Ascii.saveAt c 2 15 off 32 (rv_pc% KA.cpuProperty [26]) sp al (by omega),
      Ascii.saveAt c 2 12 off 40 (rv_pc% KA.cpuProperty [27]) sp al (by omega),
      Ascii.saveAt c 2 10 off 48 (rv_pc% KA.cpuProperty [28]) sp al (by omega),
      Ascii.saveAt c 2 16 off 56 (rv_pc% KA.cpuProperty [29]) sp al (by omega),
      Ascii.saveAt c 2 11 off 64 (rv_pc% KA.cpuProperty [30]) sp al (by omega),
      Runtime.Stack.stackStore c .sb 2 0 72 (addr (off+72)) (rv_pc% KA.cpuProperty [31]) (off+72) e
        (hl := sb.1) (hc := sb.2) (ho := slot.index),
      Runtime.Stack.branch .BEQ 10 0 0x8a false entryPC cond]
  rfl

theorem initializedKeep {d : Nat} (r : RegMap) (st : Bytes) (h : off+73 ≤ d) :
    pack r st off d = st d := by
  unfold pack
  repeat' rw [write,ite_eq_right (by omega)]

theorem initialized {len ptr : PAddr} (hl : r.get 10 = len) (hp : r.get 12 = ptr)
    (tree : r.get 15 = KA.deviceTree) (st : Bytes) (off : Nat) :
    let t := pack r st off
    read t off 8 = ptr ∧ read t (off+8) 8 = len ∧ read t (off+32) 8 = KA.deviceTree ∧
      t (off+72) = 0 := by
  have kept (s : Bytes) (d : Nat) (h : d+8 ≤ off+72) :
      read (write s (off+72) 1 0) d 8 = read s d 8 := by
    apply Allocation.read_ext
    intro j hj
    rw [write,ite_eq_right (by omega)]
  refine ⟨?_,?_,?_,?_⟩
  · simp (disch := omega) only [pack,kept,Node.read_other,Node.read_write,hp,Nat.add_zero]
  · simp (disch := omega) only [pack,kept,Node.read_other,Node.read_write,hl]
  · simp (disch := omega) only [pack,kept,Node.read_other,Node.read_write,tree]
  rw [pack,write,ite_eq_left (by omega),Nat.sub_self]
  rfl

end M0.Runtime.Allocation.Processors.Lookup
