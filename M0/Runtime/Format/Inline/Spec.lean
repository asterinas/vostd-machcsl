import M0.Runtime.Format.Inline.Code
import M0.Runtime.Format.Epilogue.Spec
import M0.Runtime.Format.Body
import M0.Runtime.WriteStr.Link

/-! The nested call of the page-table log encodes the string length
in the odd value in a3. The writer receives the original string pointer
in a1 and the decoded length in a2. -/
namespace M0.Runtime.Format.Console.Inline
open MachCSL LeanRV64D M0.Early M0.Mapped

def textAt := Kspace.Record.messagePtr
def text := textBytes Kspace.Record.messageText
abbrev byteCount := Kspace.Record.messageSize
def Text (img : Image) := bytesOK img (textAt+byteCount) textAt text = true

structure Args (r : RegMap) : Prop where
  ra : r.get 1 = returnPC
  sp : r.get 2 = localSP .kspace
  out : r.get 10 = KA.serialPort+2
  table : r.get 11 = vtable
  ptr : r.get 12 = textAt
  len : r.get 13 = Kspace.Record.len

def stack (r : RegMap) (xs : Bytes) := Layer.spill .kspace .inner r xs

def call (r : RegMap) :=
  let q := Layer.regs .kspace .inner r
  let u := ((((q.set 6 writerPC).set 8 byteCount).set 10 (KA.serialPort+2)).set 11 textAt).set 12 byteCount
  (saved.foldl (fun s k => s.set k (r.get k)) u).set 2 (localSP .kspace)

def result (r : RegMap) (v : PAddr) :=
  sent (WriteStr.requestAt (call r) textAt byteCount 0x49) (textAt+byteCount) v

structure Done (r : RegMap) (xs : Bytes) (q : RegMap) (ys : Bytes) :
    Prop extends Returned r q (localSP .kspace) where
  gp : q.get 3 = r.get 3
  s10 : q.get 26 = r.get 26
  s11 : q.get 27 = r.get 27
  above : ∀ j, LogFrame.kspace.top - 112 ≤ j → ys j = xs j

end M0.Runtime.Format.Console.Inline
