import M0.Runtime.Init.Logger.Command.Link
import M0.Runtime.Init.Logger.Exchange
import M0.Layout.AddressPair

/-! The caller reads the published log level, sets the maximum and passes
the linked object and vtable to log::set_logger. Decode the interleaved
address pairs from the same rows covered by the execution proof. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- The interleaved AUIPC pairs and replayed stores share these PCs.
All offsets within this basic block are relative to its first AUIPC. -/
def logPC := setupPC + 4
def storePC := setupPC + 0xc
def lookupPC := setupPC + 0x10
def maxPC := setupPC + 0x16
def objectPC := setupPC + 0x1e
def vtablePC := objectPC + 4
def retPC := setupPC + 0x36
def logPA := KA.highPA KA.logLevel
def maxPA := KA.highPA KA.maxLogLevel
def objectPA := KA.highPA KA.logObject

def tablePair : AddressPair.Pair :=
  ⟨rv_row% KA.initSnapshot [setupPC], rv_row% KA.initSnapshot [setupPC + 8]⟩
def objectPair : AddressPair.Pair :=
  ⟨rv_row% KA.initSnapshot [objectPC], rv_row% KA.initSnapshot [objectPC + 8]⟩
def vtablePair : AddressPair.Pair :=
  ⟨rv_row% KA.initSnapshot [vtablePC], rv_row% KA.initSnapshot [vtablePC + 8]⟩
def tableBase := AddressPair.target tablePair setupPC
def lookupVA := tableBase + 8
def object := AddressPair.target objectPair objectPC
def vtable := AddressPair.target vtablePair vtablePC
def table : Sample := ⟨(lookupVA - KA.roStart).toNat,1,1,5⟩

def setup : List Site := rv_sites% KA.initSnapshot
  [setupPC, retPC, KA.setLogger, enterPC]

def work (ro dt : Bytes) : Memory :=
  ⟨logPA,1,fun _ => 0⟩ :: ⟨maxPA,8,fun _ => 0⟩ :: sharedMem ro dt

def levels (ro dt : Bytes) : Memory :=
  ⟨logPA,1,write (fun _ => 0) 0 1 8⟩ ::
  ⟨maxPA,8,write (fun _ => 0) 0 8 5⟩ :: sharedMem ro dt

def beforeLevel (r : RegMap) :=
  let a := r.set 11 (AddressPair.intermediate tablePair setupPC)
  (a.set 12 (PcRel.upper logPC KA.logLevel)).set 11 tableBase

def atLookup (r : RegMap) := (beforeLevel r).set 10 lookupVA
def atMax (r : RegMap) := ((atLookup r).set 10 5).set 11 (PcRel.upper maxPC KA.maxLogLevel)

def beforeLogger (r : RegMap) : RegMap :=
  let a := (atMax r).set 10 (AddressPair.intermediate objectPair objectPC)
  let b := ((a.set 11 (AddressPair.intermediate vtablePair vtablePC)).set 10 object).set 11 vtable
  (b.set 1 (PcRel.upper (retPC - 8) KA.setLogger)).set 1 retPC

def ready (r : RegMap) : RegMap :=
  let e := (beforeLogger r).set 12 (PcRel.upper KA.setLogger KA.logState)
  (e.set 12 KA.logState).set 14 1

theorem setup_check (r : RegMap) (ro dt : Bytes) (hr : table.matchesBytes ro = true) :
    Early.run setupPC ⟨r.set 10 8, work ro dt⟩ setup =
      some (enterPC, ⟨ready (r.set 10 8), levels ro dt⟩) := by
  rw [← table.overlay_eq ro hr]
  kernel_rfl

end M0.Logger
