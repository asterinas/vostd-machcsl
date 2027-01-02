import M0.Certificates.Family.Queries.SkipFeature.Usable.Spec

/-! The two short calls in usableHarts. An enabled or absent
status continues to the mmu-type check.
Each fixed block count is the size of a branch in the linked code.
All input-dependent loops are applications of earlier contracts. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open SkipTail (addr)
open Fdt.Format (Token Head)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

inductive Status where
  | absent
  | okay
  | ok
  | denyTwo
  | denyFour
  | deny
  deriving DecidableEq

inductive Mode where
  | absent
  | compare
  | other
  deriving DecidableEq

structure Profile where
  statusFields : Nat
  status : Status
  mode : Option (Nat × Mode)
  deriving DecidableEq

def status (dt : File) (node : Fdt.Node) : Status :=
  match Fdt.stringProp dt node "status" with
  | none => .absent
  | some txt =>
    if txt == Fdt.ascii "okay" then .okay
    else if txt == Fdt.ascii "ok" then .ok
    else if txt.length == 2 then .denyTwo
    else if txt.length == 4 then .denyFour
    else .deny

def mode (dt : File) (node : Fdt.Node) : Mode :=
  match Fdt.stringProp dt node "mmu-type" with
  | none => .absent
  | some txt => if txt.length == 10 then .compare else .other

/-- Properties are consed in the source projection. Search from the
first token on the wire, counting the record that matched. -/
def count (node : Fdt.Node) (name : String) :=
  let fields := node.props.reverse
  min (fields.findIdx (fun p => p.1 == Fdt.ascii name) + 1) fields.length

def profile (dt : File) (node : Fdt.Node) : Profile :=
  let state := status dt node
  let mmu := match state with
    | .absent | .okay | .ok => some (count node "mmu-type",mode dt node)
    | _ => none
  ⟨count node "status",state,mmu⟩

/-- The 2-byte and 4-byte status branches leave through different
blocks. For the MMU only a 10-byte string reaches memcmp. -/
def Profile.ops (p : Profile) : List Op :=
  let cond := match p.status with
    | .absent => []
    | .ok | .deny => [Op.readText, .blocks 5]
    | .okay | .denyFour => [.readText, .blocks 4]
    | .denyTwo => [.readText, .blocks 6]
  let mmu := match p.mode with
    | none => []
    | some (n,.absent) => [Op.query n,.blocks 2]
    | some (n,.other) => [.query n,.blocks 2,.readText,.blocks 2]
    | some (n,.compare) => [.query n,.blocks 2,.readText,.blocks 2,.bytes,.blocks 1]
  [.blocks 1,.query p.statusFields,.blocks 2] ++ cond ++ mmu

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Usable
