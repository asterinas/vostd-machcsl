import M0.Runtime.Metadata.Borrow.Cells
import M0.Runtime.Metadata.Scan
import M0.Runtime.Allocation.Space

/-! Facts at the first metadata log call on the ordinary allocation path.
The report describes the actual frame, region table and AP copies. The
caller keeps ownership of this same frame and the remaining physical RAM. -/
namespace M0.Runtime
open MachCSL M0.Early
open Node (frame)

structure EarlyBootPost (b : BootConfig) (r : RegMap) (xs : Bytes) (m : Memory) : Prop where
  report : Report b (frame r xs m)
  space : Allocation.Space b (frame r xs m).mem
  cells : Metadata.Borrow.FirstCells (frame r xs m).mem
  pair : read xs 0x3e58 8 = Metadata.message ∧ read xs 0x3e60 8 = Metadata.argArray

/-- Keep the exact prefix for users of the full boot theorem. A continuation
can reason about the call using only `post`, independently of the parser. -/
structure Format.Origin (b : BootConfig) (s : State) (n : Nat)
    (r : RegMap) (xs : Bytes) (m : Memory) : Prop where
  reached : program.run b.ram KA.nodeFind s n = some (KA.fmtWrite,frame r xs m)
  post : EarlyBootPost b r xs m

end M0.Runtime
