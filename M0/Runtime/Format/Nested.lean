import M0.Runtime.Format.Empty

/-! Recover the argument pair for the nested formatting call from the
actual stack. Its two words need not be fixed to establish this step. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def third (r : RegMap) (v : PAddr) :=
  chooseTag ((afterEmpty r v).set 23 2) (formatString+5)

def thirdCall (r : RegMap) (v : PAddr) :=
  callArg (third r v) 32 (logSP+0x20) nestedPC

def childRegs (r : RegMap) (v : PAddr) (st : Bytes) :=
  let s := ((thirdCall r v).set 10 (metaSP+0x68)).set 6 (nestedPC+2+0xf000)
  let s := ((s.set 14 (KA.serialPort+2)).set 11 vtable).set 12 (read st 0x3e58 8)
  ((s.set 13 (read st 0x3e60 8)).set 10 (KA.serialPort+2)).set 6 (argsDisplay+10)

def childStack (r : RegMap) (v : PAddr) (st : Bytes) := formatter (stored r v st)

variable {img : Image} {st : Bytes} {rest : Memory} {b : BootConfig}

theorem toThird (r : RegMap) (v : PAddr) (tags : Tags img)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run returnPC (frame (afterEmpty r v) st rest) (afterArg ++ atTag) Allocation.imageBank =
      some (KA.fmtWrite+0x46,frame (third r v) st rest) := by
  have prepare : Early.run returnPC (frame (afterEmpty r v) st rest) afterArg Allocation.imageBank =
      some (KA.fmtWrite+0x62,frame ((afterEmpty r v).set 23 2) st rest) := by kernel_rfl
  apply chain prepare
  dsimp only [atTag,List.cons_append,List.nil_append]
  rw [load .lbu 20 19 0 (formatString+5) (KA.fmtWrite+0x66) (tags.third.word ro)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem stored_above (r : RegMap) (v : PAddr) (st : Bytes) (j : Nat) (hi : 0x3d80 ≤ j) :
    stored r v st j = st j :=
  (pushed_above _ _ _ hi).trans (buffer_above _ _ _ hi)

theorem invokeThird (r : RegMap) (v : PAddr)
    (h : Report.Stack b (Node.Cpus.memory st rest)) :
    Early.run (KA.fmtWrite+0x46) (frame (third r v) (stored r v st) rest) invoke Allocation.imageBank =
      some (nestedPC,frame (thirdCall r v) (childStack r v st) rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ptr,fn,_⟩ := h
  unfold invoke
  rw [Node.core (KA.fmtWrite+0x4a) 10 32,Node.core (KA.fmtWrite+0x4e) 11 (logSP+0x48),
      load .ld 10 11 0 (logSP+0x48) (KA.fmtWrite+0x50) (keepStack ptr (stored_above r v st)),
      load .ld 12 11 8 (logSP+0x50) (KA.fmtWrite+0x52) (keepStack fn (stored_above r v st)),
      save localSP 18 0 (KA.fmtWrite+0x54) 0x3d10,
      save localSP 9 8 (KA.fmtWrite+0x56) 0x3d18,
      save localSP 25 16 (KA.fmtWrite+0x58) 0x3d20]
  show Early.run _ _ _ _ = some _
  kernel_rfl

private theorem stackWord {a : PAddr} (k : Nat) {x : PAddr}
    (word : read st k 8 = x)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical a) 8 = true :=
      by decide +kernel)
    (pos : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical a) = k :=
      by decide +kernel) :
    Report.Word (Node.Cpus.memory st rest) (physical a) 8 x := by
  apply (Allocation.head_word (s := Span.mk _ _ st) hit).mpr
  change read st ((Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical a)) 8 = x
  rw [pos]
  exact word

theorem nestedRun (r : RegMap) (v : PAddr)
    (h : Report.Stack b (Node.Cpus.memory st rest)) :
    Early.run nestedPC (frame (thirdCall r v) (childStack r v st) rest) nested Allocation.imageBank =
      some (KA.fmtWrite,frame (childRegs r v st) (childStack r v st) rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,ptr,_⟩ := h
  have hi : ∀ j, 0x3d80 ≤ j → childStack r v st j = st j :=
    fun j hj => (above _ j hj).trans (stored_above _ _ _ j hj)
  have serial : Report.Word (Node.Cpus.memory (childStack r v st) rest)
      (physical (localSP+0)) 8 (KA.serialPort+2) :=
    stackWord 0x3d10 (by
      rw [childStack,formatter,Node.read_other _ _ _ _ (by decide),Node.read_other _ _ _ _ (by decide),
        Node.read_write])
  have table : Report.Word (Node.Cpus.memory (childStack r v st) rest) (physical (localSP+8)) 8 vtable :=
    stackWord 0x3d18 (by rw [childStack,formatter,Node.read_other _ _ _ _ (by decide),Node.read_write])
  have text : Report.Word (Node.Cpus.memory st rest) (physical (metaSP+0x68)) 8 (read st 0x3e58 8) :=
    stackWord 0x3e58 rfl
  have args : Report.Word (Node.Cpus.memory st rest) (physical (metaSP+0x70)) 8 (read st 0x3e60 8) :=
    stackWord 0x3e60 rfl
  have enter : Early.run nestedPC (frame (thirdCall r v) (childStack r v st) rest)
        (nested.take 3) Allocation.imageBank =
      some (argsDisplay,frame (((thirdCall r v).set 10 (metaSP+0x68)).set 6 (nestedPC+2+0xf000))
        (childStack r v st) rest) := by
    dsimp only [nested,List.cons_append,List.nil_append,List.take]
    rw [load .ld 10 10 0 (logSP+0x20) (nestedPC+2) (keepStack ptr hi)]
    show Early.run _ _ _ _ = some _
    kernel_rfl
  rw [← List.take_append_drop 3 nested]
  apply chain enter
  dsimp only [nested,List.cons_append,List.nil_append,List.drop]
  rw [load .ld 14 11 0 (localSP+0) (argsDisplay+2) serial,
      load .ld 11 11 8 (localSP+8) (argsDisplay+4) table,
      load .ld 12 10 0 (metaSP+0x68) (argsDisplay+6) (keepStack text hi),
      load .ld 13 10 8 (metaSP+0x70) (argsDisplay+8) (keepStack args hi)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem nextRun (r : RegMap) (v : PAddr) (data : Tables img) (tags : Tags img)
    (h : Report.Stack b (Node.Cpus.memory st rest))
    (ro : ReadOnly img (Node.Cpus.memory (buffer r st) rest)) :
    Early.run literalPC (frame (afterLiteral r v) (buffer r st) rest) nextSites Allocation.imageBank =
      some (KA.fmtWrite,frame (childRegs r v st) (childStack r v st) rest) := by
  have steps := chain (toSecond r v tags ro) (chain (emptyDisplay r v data h ro)
    (chain (toThird r v tags (ReadOnly.newStack ro (stored r v st)))
      (chain (invokeThird r v h) (nestedRun r v h))))
  simpa only [nextSites,List.append_assoc] using steps

theorem childArgs (r : RegMap) (v : PAddr) (st : Bytes) :
    let out := childRegs r v st
    out.get 2 = localSP ∧ out.get 1 = returnPC ∧ out.get 10 = KA.serialPort+2 ∧
    out.get 11 = vtable ∧ out.get 12 = read st 0x3e58 8 ∧ out.get 13 = read st 0x3e60 8 := by
  dsimp only
  repeat' first | apply And.intro | kernel_rfl

end M0.Runtime.Format.Console
