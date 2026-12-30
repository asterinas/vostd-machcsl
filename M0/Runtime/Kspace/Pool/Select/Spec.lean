import M0.Runtime.Kspace.Pool.Select.Code
import M0.Runtime.Kspace.Pool.Miss.Search.Proof
import M0.Runtime.Kspace.Pool.Miss.Return.Code
import M0.Runtime.Kspace.Pool.GlobalSearch.Spec
import M0.Runtime.Kspace.Pool.Local.Boot
import M0.Runtime.Kspace.Pool.Detach.Spec

/-! Search the local buddy set, including exact hits, higher-order
matches and exhaustion. The machine may read any prefix of the
eighteen counts starting at the requested order. -/
namespace M0.Runtime.Kspace.Pool.Select
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open GlobalSearch (counts)
open Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t : State} {g l : Model} {req k : Nat}

def blocks := Miss.Search.blocks accept
def rows := code blocks.sites

def selected (l : Model) (req : Nat) := Search.first (counts l) req 18
def foundPC := rv_pc% KA.localAllocChunk [21]
def exitPC (l : Model) (req : Nat) :=
  if selected l req < 18 then foundPC else Miss.Return.entry

structure Ready (b : BootConfig) (s : State) (g l : Model) (req : Nat) : Prop where
  order : s.regs.get 9 = BitVec.ofNat 64 req
  pool : s.regs.get 10 = Local.primary
  small : req < 18
  stored : Local.Stored b s.mem Local.primary g l

def Match (b : BootConfig) (l : Model) (req k : Nat) (t : State) :=
  ∃ a xs, l.heads k = a :: xs ∧ Detach.Ready b t req k a xs (l.tag k) Local.primary 18

structure Post (b : BootConfig) (s t : State) (g l : Model) (req : Nat) : Prop
    extends Search.Post 18 (selected l req) s t where
  stored : Local.Stored b t.mem Local.primary g l
  earlier : ∀ j, req ≤ j → j < selected l req → l.heads j = []
  hit : selected l req < 18 → Match b l req (selected l req) t

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (g l : Model) (req : Nat) : Binary.Contract GF :=
  Segment.contract cpu Miss.Search.entry (exitPC l req) blocks.sites s (Post b s · g l req)

end M0.Runtime.Kspace.Pool.Select
