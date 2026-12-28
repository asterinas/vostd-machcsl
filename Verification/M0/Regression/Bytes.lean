import Verification.M0.Fixtures
import M0.DeviceTree.DeviceTree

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

end M0.Regression
