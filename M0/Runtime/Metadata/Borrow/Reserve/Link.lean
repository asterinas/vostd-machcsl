import M0.Runtime.Metadata.Borrow.Reserve.Proof
import M0.Runtime.Metadata.Borrow.Index.Spec
import M0.Runtime.Metadata.Borrow.Lookup.Spec

/-! Use the allocator AMO with the caller's current translation token.
An enabled tracking interval or a contended lock takes a different path. -/
namespace M0.Runtime.Metadata.Borrow.Reserve
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t u v w : State} {a : Pools.Arena} {lo hi : PAddr} {f : CallFrame}

theorem afterLookup {basePtr startPtr start root base : PAddr}
    (setup : Setup.Post t u basePtr startPtr) (index : Index.Post u v start root)
    (lookup : Lookup.Post v w base 0) (empty : Report.Word w.mem tracking 8 0)
    (fields : Fields a w.mem lo 0 hi f) : Ready w := by
  refine ⟨?_,?_,?_,empty,fields.flag,fields.active⟩
  all_goals rw [lookup.regs,index.regs,setup.regs]; rfl

theorem Post.fields (post : Post s t) (initial : Fields a s.mem lo 0 hi f) :
    Fields a t.mem lo 1 hi f := by
  rw [post.mem]
  exact initial.acquire

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF}

theorem amoValid (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (l : Level) : (lock l).validWith K cpu cfg :=
  Atomic.allocatorValidWith cpu hc access (amoPC l) (amoRow l) 10 21 25
    (by cases l <;> rfl) (by cases l <;> decide +kernel)

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (h : Ready s) (l : Level := .root) :
    (contract (GF := GF) cpu s l).Valid phys K cpu cfg := by
  have branch := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (enter l h)
  have lockStep := Atomic.Update.liftWith (amoValid cpu hc access l) (takeLock l h)
  have active := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (confirm l h)
  have path := (branch.append lockStep).append active
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path .rfl
  iintro H
  iexists result s
  iframe H
  ipureintro
  exact postOf h

end M0.Runtime.Metadata.Borrow.Reserve
