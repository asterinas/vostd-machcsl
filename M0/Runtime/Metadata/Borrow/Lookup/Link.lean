import M0.Runtime.Metadata.Borrow.Lookup.Proof
import M0.Runtime.Metadata.Borrow.Index.Link
import M0.Runtime.Metadata.Borrow.Captured.Index

/-! Every in-range iteration selects the same root entry for every
admissible descriptor region. Its word remains separately owned across the read. -/
namespace M0.Runtime.Metadata.Borrow.Lookup
open MachCSL M0.Early M0.Mapped Allocation Iris
open FrameMeta (metaSP trackedStart)
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

variable {b : BootConfig} {s t u v : State} {base ptr source pa : PAddr}

def rootPA := KA.rootPageTable + 448*8
def rootVA := rootPA + Setup.direct

theorem cursor (p : Plan b) (map : Descriptor.covered b)
    (hi : u.regs.get 20 < Descriptor.pages b)
    (index : Index.Post u v (trackedStart b) KA.rootPageTable) :
    v.regs.get 26 = rootVA := by
  have offset : Index.offset (u.regs.get 20) (trackedStart b) = 448*8 :=
    Captured.rootOffset p map hi
  rw [index.slot,Index.cursor,offset]
  decide +kernel

theorem fromSlots (p : Plan b) (map : Descriptor.covered b)
    (hi : u.regs.get 20 < Descriptor.pages b)
    (sp : u.regs.get 2 = metaSP + (-224))
    (slot : Read imageBank u.mem (metaSP + (-224) + 72) 8 (metaSP+32))
    (page : Read imageBank u.mem (metaSP+32) 8 base)
    (index : Index.Post u v (trackedStart b) KA.rootPageTable) :
    Ready v (metaSP+32) base rootPA := by
  have pos := cursor p map hi index
  have stack : v.regs.get 2 = metaSP + (-224) := by rw [index.regs]; exact sp
  refine ⟨?_,?_,?_,?_,?_,by decide +kernel⟩
  · rw [pos]
    decide +kernel
  · rw [pos]
    decide +kernel
  · rw [index.mem,stack]
    exact slot
  · rw [index.mem]
    exact page
  rw [stack]
  decide +kernel

theorem afterIndex (p : Plan b) (map : Descriptor.covered b)
    (sp : s.regs.get 2 = metaSP + (-224)) (page : Read imageBank s.mem (metaSP+32) 8 base)
    (positive : Descriptor.pages b ≠ 0)
    (h : Capture.Post s t (Descriptor.pages b)) (setup : Setup.Post t u (metaSP+32) source)
    (index : Index.Post u v (trackedStart b) KA.rootPageTable) :
    Ready v (metaSP+32) base rootPA := by
  have first : u.regs.get 20 = 0 := by rw [setup.regs]; rfl
  have hi : u.regs.get 20 < Descriptor.pages b := by
    rw [first]
    change 0 < (Descriptor.pages b).toNat
    exact Nat.pos_of_ne_zero (fun hz => positive (BitVec.eq_of_toNat_eq hz))
  have ptr : t.regs.get 2 = metaSP + (-224) := by rw [h.regs]; exact sp
  refine fromSlots p map hi (by rw [setup.regs]; exact ptr) ?_
    (Index.untouched sp page h setup) index
  rw [← ptr]
  exact setup.saved (t.regs.get 2+72,metaSP+32) (List.mem_of_getElem? (i := 4) rfl)

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s ptr base pa) (pte : PAddr := 0) :
    (contract (GF := GF) cpu s base pa pte).Valid phys K cpu cfg :=
  Segment.Cell.valid cpu hc bank access (run h pte)

end M0.Runtime.Metadata.Borrow.Lookup
