import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Open

/-! The same machine path rule covers all three descriptor guards.
It starts at the return of the first linear mapping and ends at the
call of CursorMut::map for the first descriptor leaf. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) rows KA.cursorMap
      iprop(∃ parent : PAddr, ∃ v : State, ⌜Mapping img b s v r a x word parent⌝ ∗
        v.own cpu ∗ owned b real r a word parent) := by
  have pre := toProbe (rsw := rsw) (real := real) cpu hc image p cov ram elf h small isa
  rw [rows,openRows,List.append_assoc]
  refine pre.bind (own := fun t : State => iprop(t.own cpu ∗ Fill.owned b real r a word)) ?_
  intro t probed
  have openPath := rejoin (rsw := rsw) (real := real) cpu hc image p cov ram elf small probed
  exact openPath.bind (own := fun z : State =>
    iprop(z.own cpu ∗ owned b real r a word (t.regs.get 9)))
    (fun _ out => mapRequest cpu hc image p ram region small probed out)

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
