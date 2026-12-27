import M0.DeviceTree.Node.Published
import M0.DeviceTree.Iterator.EndCount

/-! Exercise the actual child iterator on small structure-block slices.
Only the four bytes of one token are present. A nonzero
background reveals the width and position of the result and flag stores. -/

namespace Tests.Iterator
open MachCSL M0 M0.Early M0.Runtime

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

private def tokenBytes (tok n : Nat) : File := ⟨n,[tok <<< 24]⟩

private def stack : Bytes :=
  let st := write (fun _ => 0x5a) 0x188 8 (Rust.linearVA bootConfig.dtb)
  write (write st 0x190 8 4) 0x1d0 1 0

private def registers [Stack.Window] : RegMap :=
  let r : RegMap := fun i => 0xb000 + BitVec.setWidth 64 i
  let r := (r.set 1 0x4000).set 2 (Stack.addr 0x100)
  (r.set 10 (Stack.addr 0x118)).set 11 (Stack.addr 0x188)

private def start [Stack.Window] (tok n : Nat) :=
  Stack.frame registers stack [Node.blob bootConfig.dtb (tokenBytes tok n)]

private def empty [Stack.Window] (tok n : Nat) : Bool :=
  match program.run bootConfig.ram KA.fdtChild (start tok n) 15 with
  | some (pc,⟨r, s :: _⟩) =>
      pc == 0x4000 && r.get 2 == Stack.addr 0x100 && r.get 10 == 1 &&
      ([1,3,4,8,9,18,19,20,21,22,23,24,25,26,27] : List (BitVec 5)).all
        (fun d => r.get d == registers.get d) &&
      Early.read s.bytes 0x118 8 == 0 && s.bytes 0x117 == 0x5a && s.bytes 0x120 == 0x5a &&
      Early.read s.bytes 0x188 8 == Rust.linearVA bootConfig.dtb &&
      Early.read s.bytes 0x190 8 == 4 && s.bytes 0x1d0 == 1 &&
      s.bytes 0x1cf == 0x5a && s.bytes 0x1d1 == 0x5a
  | _ => false

example : Runtime.Iterator.Layout 0x100 0x118 0x188 := by constructor <;> decide +kernel
example : @Runtime.Iterator.Layout Stack.Window.deep 0x100 0x118 0x188 := by
  letI : Stack.Window := Stack.Window.deep
  constructor <;> decide +kernel

example : empty 2 4 = true := by decide +kernel
example : empty 3 4 = true := by decide +kernel
example : @empty Stack.Window.deep 9 4 = true := by decide +kernel
example : empty 2 3 = false := by decide +kernel
example : (program.run bootConfig.ram KA.fdtChild (start 1 4) 13).map Prod.fst =
    some (KA.fdtChild + 0x76) := by decide +kernel

example [Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image} {m : Memory}
    (i : Input machine dt pa fw) (ok : i.tailOK img = true)
    (h : Node.PublishedFrom pa dt m img) (st : Bytes) :
    Node.Descriptor (Node.Cpus.memory st (Node.blob pa dt :: m)) pa dt :=
  h.globals i ok st

end Tests.Iterator
