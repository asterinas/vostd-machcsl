import M0.Code.Advance
import M0.Layout.PcRel
import M0.Runtime.Format.Empty

/-! Recover the argument pair for the nested formatting call from the
actual stack. Its two words need not be fixed to establish this step. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def third (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) :=
  chooseTag ((afterEmpty r v d).set 23 2) (formatString+5)

def thirdCall (r : RegMap) (v : PAddr) (d : LogFrame := .metadata) :=
  callArg (third r v d) 32 (d.caller+0x20) nestedPC d

def childRegs (r : RegMap) (v : PAddr) (st : Bytes) (d : LogFrame := .metadata) :=
  let s := ((thirdCall r v d).set 10 (payload d)).set 6 (PcRel.upper (rv_next% nestedPC [1]) argsDisplay)
  let s := ((s.set 14 (KA.serialPort+2)).set 11 vtable).set 12 (read st (payloadOff d) 8)
  ((s.set 13 (read st (payloadOff d+8) 8)).set 10 (KA.serialPort+2)).set 6 (rv_next% argsDisplay [5])

def childStack (r : RegMap) (v : PAddr) (st : Bytes) (d : LogFrame := .metadata) := formatter (stored r v st d) d

variable {img : Image} {st : Bytes} {rest : Memory} {b : BootConfig}

theorem toThird (d : LogFrame) (r : RegMap) (v : PAddr) (tags : Tags img)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run returnPC (frame (afterEmpty r v d) st rest) (afterArg ++ atTag) Allocation.imageBank =
      some ((rv_pc% KA.fmtWrite [26]),frame (third r v d) st rest) := by
  have prepare : Early.run returnPC (frame (afterEmpty r v d) st rest) afterArg Allocation.imageBank =
      some ((rv_pc% KA.fmtWrite [37]),frame ((afterEmpty r v d).set 23 2) st rest) := by kernel_rfl
  apply chain prepare
  dsimp only [atTag,List.cons_append,List.nil_append]
  rw [load .lbu 20 19 0 (formatString+5) (rv_pc% KA.fmtWrite [38]) (tags.third.word ro)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem stored_above (d : LogFrame) (r : RegMap) (v : PAddr) (st : Bytes) (j : Nat) (hi : d.top ≤ j) :
    stored r v st d j = st j :=
  (pushed_above d _ _ _ hi).trans (buffer_above d _ _ _ hi)

theorem invokeThird (d : LogFrame) (r : RegMap) (v : PAddr)
    (h : LogArgs d (Node.Cpus.memory st rest)) :
    Early.run (rv_pc% KA.fmtWrite [26]) (frame (third r v d) (stored r v st d) rest) invoke Allocation.imageBank =
      some (nestedPC,frame (thirdCall r v d) (childStack r v st d) rest) := by
  have ptr := h.third
  have fn := h.dataFmt
  unfold invoke
  rw [Node.core (rv_pc% KA.fmtWrite [27]) 10 32,Node.core (rv_pc% KA.fmtWrite [28]) 11 (d.caller+0x48) (ok := by intro; cases d <;> kernel_rfl),
      load .ld 10 11 0 (d.caller+0x48) (rv_pc% KA.fmtWrite [29]) (keepStackAt d ptr (stored_above d r v st)),
      load .ld 12 11 8 (d.caller+0x50) (rv_pc% KA.fmtWrite [30]) (keepStackAt d fn (stored_above d r v st)),
      save (localSP d) 18 0 (rv_pc% KA.fmtWrite [31]) (d.top - 0x70),
      save (localSP d) 9 8 (rv_pc% KA.fmtWrite [32]) (d.top - 0x68),
      save (localSP d) 25 16 (rv_pc% KA.fmtWrite [33]) (d.top - 0x60)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

private theorem stackWord {a : PAddr} (k : Nat) {x : PAddr}
    (word : read st k 8 = x)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical a) 8 = true :=
      by cases ‹LogFrame› <;> decide +kernel)
    (pos : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical a) = k :=
      by cases ‹LogFrame› <;> decide +kernel) :
    Report.Word (Node.Cpus.memory st rest) (physical a) 8 x := by
  apply (Allocation.head_word (s := Span.mk _ _ st) hit).mpr
  change read st ((Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical a)) 8 = x
  rw [pos]
  exact word

theorem nestedRun (d : LogFrame) (r : RegMap) (v : PAddr)
    (h : LogArgs d (Node.Cpus.memory st rest)) :
    Early.run nestedPC (frame (thirdCall r v d) (childStack r v st d) rest) nested Allocation.imageBank =
      some (KA.fmtWrite,frame (childRegs r v st d) (childStack r v st d) rest) := by
  have ptr := h.payloadPtr
  have hi : ∀ j, d.top ≤ j → childStack r v st d j = st j :=
    fun j hj => (above d _ j hj).trans (stored_above d _ _ _ j hj)
  have serial : Report.Word (Node.Cpus.memory (childStack r v st d) rest)
      (physical ((localSP d)+0)) 8 (KA.serialPort+2) :=
    stackWord (d.top - 0x70) (by
      rw [childStack,formatter,Node.read_other _ _ _ _ (by cases d <;> decide +kernel),Node.read_other _ _ _ _ (by cases d <;> decide +kernel),
        Node.read_write])
  have table : Report.Word (Node.Cpus.memory (childStack r v st d) rest) (physical ((localSP d)+8)) 8 vtable :=
    stackWord (d.top - 0x68) (by rw [childStack,formatter,Node.read_other _ _ _ _ (by cases d <;> decide +kernel),Node.read_write])
  have text : Report.Word (Node.Cpus.memory st rest) (physical (payload d)) 8 (read st (payloadOff d) 8) :=
    stackWord (payloadOff d) rfl
  have args : Report.Word (Node.Cpus.memory st rest) (physical (payload d+8)) 8 (read st (payloadOff d+8) 8) :=
    stackWord (payloadOff d+8) rfl
  have enter : Early.run nestedPC (frame (thirdCall r v d) (childStack r v st d) rest)
        (nested.take 3) Allocation.imageBank =
      some (argsDisplay,frame (((thirdCall r v d).set 10 (payload d)).set 6 (PcRel.upper (rv_next% nestedPC [1]) argsDisplay))
        (childStack r v st d) rest) := by
    dsimp only [nested,List.cons_append,List.nil_append,List.take]
    rw [load .ld 10 10 0 (d.caller+0x20) (rv_next% nestedPC [1]) (keepStackAt d ptr hi)]
    show Early.run _ _ _ _ = some _
    cases d <;> kernel_rfl
  rw [← List.take_append_drop 3 nested]
  apply chain enter
  dsimp only [nested,List.cons_append,List.nil_append,List.drop]
  rw [load .ld 14 11 0 ((localSP d)+0) (rv_next% argsDisplay [1]) serial,
      load .ld 11 11 8 ((localSP d)+8) (rv_next% argsDisplay [2]) table,
      load .ld 12 10 0 (payload d) (rv_next% argsDisplay [3]) (keepStackAt d text hi),
      load .ld 13 10 8 (payload d+8) (rv_next% argsDisplay [4]) (keepStackAt d args hi)]
  show Early.run _ _ _ _ = some _
  cases d <;> kernel_rfl

theorem nextRun (d : LogFrame) (r : RegMap) (v : PAddr) (data : Tables img) (tags : Tags img)
    (h : LogArgs d (Node.Cpus.memory st rest))
    (ro : ReadOnly img (Node.Cpus.memory (buffer r st d) rest)) :
    Early.run literalPC (frame (afterLiteral r v d) (buffer r st d) rest) nextSites Allocation.imageBank =
      some (KA.fmtWrite,frame (childRegs r v st d) (childStack r v st d) rest) := by
  have steps := chain (toSecond d r v tags ro) (chain (emptyDisplay d r v data h ro)
    (chain (toThird d r v tags (ReadOnly.newStack ro (stored r v st d)))
      (chain (invokeThird d r v h) (nestedRun d r v h))))
  simpa only [nextSites,List.append_assoc] using steps

theorem childArgs (d : LogFrame) (r : RegMap) (v : PAddr) (st : Bytes) :
    let out := childRegs r v st d
    out.get 2 = (localSP d) ∧ out.get 1 = returnPC ∧ out.get 10 = KA.serialPort+2 ∧
    out.get 11 = vtable ∧ out.get 12 = read st (payloadOff d) 8 ∧ out.get 13 = read st (payloadOff d+8) 8 := by
  dsimp only
  repeat' first | apply And.intro | kernel_rfl

end M0.Runtime.Format.Console
