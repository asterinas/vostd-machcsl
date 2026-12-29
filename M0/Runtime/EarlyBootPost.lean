import M0.Runtime.Kspace.Cache.Seed
import M0.Runtime.Metadata.Caller
import M0.Runtime.Metadata.Borrow.Cells
import M0.Runtime.Metadata.Scan
import M0.Runtime.Allocation.Space

/-! Facts at the first metadata log call on the ordinary allocation path.
The report describes the actual frame, region table and AP copies. The
caller keeps ownership of this same frame and the remaining physical RAM. -/
namespace M0.Runtime
open MachCSL M0.Early
open Node (frame)

/-- Runtime verbosity and the custom logger installation flag. -/
structure Metadata.LogFlags (m : Memory) : Prop where
  level : Report.Word m Logger.logPA 1 8
  custom : Report.Word m (Logger.logPA+24) 1 0

structure EarlyBootPost (b : BootConfig) (r : RegMap) (xs : Bytes) (m : Memory) : Prop where
  report : Report b (frame r xs m)
  space : Allocation.Space b (frame r xs m).mem
  cells : Metadata.Borrow.FirstCells (frame r xs m).mem
  pair : read xs 0x3e58 8 = Metadata.message ∧ read xs 0x3e60 8 = Metadata.argArray
  s0 : read xs 0x3de0 8 = KA.earlyInfo
  saved : Metadata.Caller.Held (frame r xs m).mem
  flags : Metadata.LogFlags (frame r xs m).mem

/-- Keep the exact prefix for users of the full boot theorem. A continuation
can reason about the call using `post` and `cache`, independently of the parser. -/
structure Format.Origin (img : Image) (b : BootConfig) (s : State) (n : Nat)
    (r : RegMap) (xs : Bytes) (m : Memory) : Prop where
  reached : program.run b.ram KA.nodeFind s n = some (KA.fmtWrite,frame r xs m)
  post : EarlyBootPost b r xs m
  cache : Kspace.Cache.Seed img (frame r xs m).mem

end M0.Runtime
