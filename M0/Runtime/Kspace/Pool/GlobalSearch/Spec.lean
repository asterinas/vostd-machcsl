import M0.Code.PoolGlobalImage
import M0.Runtime.Kspace.Pool.Search.Code
import M0.Runtime.FrameAllocator.Lists.Stored

/-! Instantiation for the 32 global buckets already stored by the
frame allocator. All model lists and the requested order are inputs. -/
namespace M0.Runtime.Kspace.Pool.GlobalSearch
open MachCSL M0.Early Metadata FrameAllocator Iris

def entry := rv_pc% KA.globalAllocChunk [141]
def emptyPC := rv_pc% KA.globalAllocChunk [159]
def foundPC := rv_pc% KA.globalAllocChunk [21]

def blocks : Search.Code where
  first := rv_sites% KA.poolGlobalSnapshot [entry,rv_pc% KA.globalAllocChunk [148]]
  check := rv_sites% KA.poolGlobalSnapshot [rv_pc% KA.globalAllocChunk [148],rv_pc% KA.globalAllocChunk [150]]
  setup := rv_sites% KA.poolGlobalSnapshot [rv_pc% KA.globalAllocChunk [150],rv_pc% KA.globalAllocChunk [153]]
  probe := rv_sites% KA.poolGlobalSnapshot [rv_pc% KA.globalAllocChunk [153],rv_pc% KA.globalAllocChunk [155]]
  advance := rv_sites% KA.poolGlobalSnapshot [rv_pc% KA.globalAllocChunk [155],emptyPC]
  accept := rv_sites% KA.poolGlobalSnapshot [rv_pc% KA.globalAllocChunk [176],rv_pc% KA.globalAllocChunk [179]]

def sites := blocks.sites
def rows := code sites

theorem size : rows.length = 21 ∧ (rows.map Prod.fst).Nodup := by decide +kernel
theorem linked : Search.Linked KA.globalAllocChunk 32 blocks := by
  constructor <;> first | kernel_rfl | decide +kernel
theorem accept {req k : Nat} : Search.Accept KA.globalAllocChunk blocks req 32 k := by
  intro _ _
  kernel_rfl

def counts (model : Lists.Model) (i : Nat) := BitVec.ofNat 64 (model.heads i).length
def selected (model : Lists.Model) (req : Nat) := Search.first (counts model) req 32
def exitPC (model : Lists.Model) (req : Nat) :=
  if selected model req < 32 then foundPC else emptyPC

structure Ready (b : BootConfig) (model : Lists.Model) (req : Nat) (s : State) : Prop where
  small : req < 32
  order : s.regs.get 9 = BitVec.ofNat 64 req
  pool : s.regs.get 10 = Buddy.set
  stored : Lists.Stored b s.mem model

abbrev Post (model : Lists.Model) (req : Nat) := Search.Post 32 (selected model req)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (model : Lists.Model) (req : Nat) (s : State) : Binary.Contract GF :=
  Borrow.Segment.contract cpu entry (exitPC model req) sites s (Post model req s)

end M0.Runtime.Kspace.Pool.GlobalSearch
