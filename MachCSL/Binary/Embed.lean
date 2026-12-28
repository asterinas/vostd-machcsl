import Lean
import MachCSL.Binary.Elf

/-! Embed the actual bytes at elaboration time. Clients checking local artifacts
should invoke Lean directly on their verification file after each relink. -/

namespace MachCSL.Binary

variable [platform : Board]
open Lean Elab Term

def embed (path : System.FilePath) : TermElabM Lean.Expr := do
  let bytes ← IO.FS.readBinFile path
  let file := File.pack bytes
  -- Round-trip every byte before embedding the packed literals.
  let chunks := file.chunks.toArray
  for i in [:bytes.size] do
    let x := chunks[i / chunkSize]! >>> (8 * (i % chunkSize))
    unless x % 256 == bytes[i]!.toNat do
      throwError "{path} literal packing mismatch at offset {i}"
  logInfo m!"{path} has {file.size} bytes"
  return mkApp2 (mkConst ``File.mk) (toExpr file.size) (toExpr file.chunks)

elab "binary_file% " path:str : term => embed path.getString

end MachCSL.Binary
