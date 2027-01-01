import Verification.M0.Search.Children
import Verification.M0.Search.Extensions
import Verification.M0.Search.Memory
import Verification.M0.Search.Structural
import Verification.M0.DeviceTree

/-! Optional query proofs for the QEMU virt layout. Only the sample is
used to propose code paths. A target still supplies its own tree, stack
bounds, observed reads, complete register and return-value checks. -/
namespace M0.VirtualQueries
open Lean Elab Command MachCSL M0.Runtime M0.FileChecks

set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

/-- A custom installation may have only its selected DTB. In that case
the regular verifier works without a QEMU proof library. -/
elab "derive_virt_queries" : command => do
  let path : System.FilePath := Inputs.defaultTree
  unless ← path.pathExists do return
  let dt := Binary.File.pack (← IO.FS.readBinFile path)
  let some doc := Fdt.Format.decode dt .opaque | return
  let .found _ := (Fdt.Format.Library.report doc "chosen").outcome | return
  let .found _ := (Fdt.Format.Library.report doc "cpus").outcome | return
  let .missing := (Fdt.Format.Library.report doc "reserved-memory").outcome | return
  let .missing := (Fdt.Format.Library.report doc "aliases").outcome | return
  let src := mkIdent `source
  let arg := mkIdent `arguments
  let rd := mkIdent `initrd
  let res := mkIdent `tables
  let cpu := mkIdent `processors
  let mem := mkIdent `memory
  let isa := mkIdent `extensions
  let iterators := mkIdent `iterators
  let literal := Syntax.mkStrLit Inputs.defaultTree
  elabCommand (← `(def $src : File := binary_file% $literal))
  elabCommand (← `(derive_chosen $src as $arg))
  elabCommand (← `(derive_initrd $src as $rd))
  elabCommand (← `(derive_reservations $src as $res))
  if let .found _ := (Fdt.Format.Library.report doc "memory").outcome then
    elabCommand (← `(derive_memory $src as $mem))
  elabCommand (← `(derive_cpus $src as $cpu))
  elabCommand (← `(derive_iterators 5,6,7,8 as $iterators))
  elabCommand (← `(derive_extension_search $src as $isa))

derive_virt_queries

end M0.VirtualQueries
