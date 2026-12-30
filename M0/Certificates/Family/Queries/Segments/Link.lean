import M0.Certificates.Family.Queries.ByteCompare.Link
import M0.Certificates.Family.Queries.ByteLead.Link
import M0.Certificates.Family.Queries.ISARecords.Link
import M0.Certificates.Family.Queries.Property.Name
import M0.Certificates.Family.Queries.Nop

/-! Use the property header and name scan at any nesting depth. When
the caller also has a checked CPU or topology subtree, try that larger
segment first. Neither rule requires a complete search layout. -/
namespace M0.Runtime.Reloc.Family.Queries.Segments
open MachCSL Pattern

variable [w : Stack.Window]

/-- Construct both rules once. In particular, the DTB mask must not
be recomputed at every instruction outside the selected call. -/
def Rule.atPC {h : Mask} {d : Data} (site : PAddr) (here other : Rule h d) : Rule h d where
  apply pc s := if pc == site then here.apply pc s else other.apply pc s
  sound := by
    intro pc s n q hit
    split at hit
    · exact here.sound hit
    exact other.sound hit

/-- The comparison may be called directly, or continued after a cut
at the head of the inner loop. The length test on ISA keys precedes the byte comparisons. -/
def bytes (h : Mask) (d : Data) : Rule h d :=
  let cmp := ByteCompare.rule h d
  let scans := Rule.atPC Ascii.leadPC (ByteLead.rule h d) (ByteScan.rule h d)
  let compare := Rule.atPC KA.memcmp cmp (Rule.atPC Allocation.Processors.Compare.pc cmp scans)
  Rule.atPC ISARecords.start (ISARecords.rule h d) compare

/-- Connect already checked visits across a node transition. This
also handles shorter caller-specific paths that do not scan any name. -/
def direct (dt : File) (d : Data) (n : Nat) : Plan dt d n where
  apply c := advance (bytes (scanMask dt) d) c n
  sound := by
    intro c t hit
    rwa [advance_eq] at hit

private def field (dt : File) (d : Data) (text : d.text = Dtb.byte dt)
    (size : d.size = dt.size) (mask : Mask) : Rule mask d where
  apply pc s := do
    let key ← Node.Property.lookup dt (Property.header dt s).nameOffset.toNat
    let q ← (Property.Name.throughNul dt d key text size mask).apply (Cut.freeze pc s)
    return (3 + (4 + (2*key.length+1)),q)
  sound := by
    intro pc s n q hit
    obtain ⟨key,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨t,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    exact (Property.Name.throughNul dt d key text size mask).sound ok

/-- Both the parser and the selected ISA branches read property
headers. Only the latter may inspect an enabled CPU's status bytes. -/
def names (dt : File) (d : Data) (text : d.text = Dtb.byte dt := by rfl)
    (size : d.size = dt.size := by rfl) (mask : Mask := scanMask dt) : Rule mask d :=
  Rule.atPC Nop.restart (Nop.rule mask d)
    (Rule.atPC Property.Header.pc (field dt d text size mask) (bytes mask d))

private def sweep (pick : Cut → Sweep.SiteProof w) (dt : File) (h : Mask) (d : Data) : Rule h d where
  apply pc s := Sweep.series pick dt h d Sweep.batchSize (Cut.freeze pc s)
  sound hit := Sweep.series_ok hit

def subtrees (pick : Cut → Sweep.SiteProof w) (dt : File) (d : Data)
    (text : d.text = Dtb.byte dt := by rfl) (size : d.size = dt.size := by rfl) :
    Rule (scanMask dt) d :=
  Rule.atPC Sweep.startPC (sweep pick dt (scanMask dt) d) (names dt d text size)

end M0.Runtime.Reloc.Family.Queries.Segments
