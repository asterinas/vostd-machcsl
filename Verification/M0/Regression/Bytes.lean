import Verification.M0.Fixtures
import M0.DeviceTree.DeviceTree
import M0.Certificates.Family.BankBytes

/-! Byte encoders shared by the edited DTB fixtures. -/
namespace M0.Regression
open Lean MachCSL M0.Runtime

def rawBytes (dt : File) := ByteArray.mk (Array.ofFn fun i : Fin dt.size => (dt.byte i).toUInt8)

def word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
  (v >>> 8).toUInt8,v.toUInt8]

def fileExpr (f : File) := mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr f.size) (toExpr f.chunks)

def zeroField (len key : Nat) :=
  word 3 ++ word len ++ word key ++ ByteArray.mk (Array.replicate (Fdt.align4 len) 0)

def nodeBytes (s : String) (fields : ByteArray) :=
  word 1 ++ s.toUTF8 ++
  ByteArray.mk (Array.replicate (Fdt.align4 (s.utf8ByteSize+1)-s.utf8ByteSize) 0) ++
  fields ++ word 2

open Reloc.Family in
/-- Keep each hart ID and widen its entire reg field, repairing the
structure and string-block offsets after the insertion. -/
def twoCellIds (dt : File) : Option File := do
  let tree ← Fdt.parse dt
  let count ← tree.cpus.get "#address-cells"
  let mut bytes := rawBytes (Edit.write dt count.off 4 2)
  for cpu in tree.children.reverse do
    if !cpu.named "cpu" then continue
    let reg ← cpu.get "reg"
    guard (reg.len == 4)
    bytes := bytes.extract 0 (reg.off-8) ++ word 8 ++
      bytes.extract (reg.off-4) reg.off ++ word 0 ++ bytes.extract reg.off bytes.size
  let file := MachCSL.Binary.File.pack bytes
  return Edit.write (Edit.write (Edit.write file 4 4 file.size)
    12 4 (Fdt.word dt 12 + file.size - dt.size)) 36 4 (Fdt.word dt 36 + file.size - dt.size)

end M0.Regression
