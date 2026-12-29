import M0.Runtime.Format.Message
import M0.Runtime.PadIntegral.Link

/-! The range callback has returned successfully to core::fmt::write.
Both endpoint encodings determine the stack scratch left by the calls.
The outer return context above the formatter remains intact. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped

structure RangeResultAt (d : LogSite) (base limit : PAddr) (r : RegMap) (st : Bytes) (u : RegMap) (ys : Bytes) : Prop where
  ok : u.get 10 = 0
  sp : u.get 2 = innerSP d
  cursor : u.get 19 = tagAt d+5
  index : u.get 23 = 0
  gp : u.get 3 = r.get 3
  s10 : u.get 26 = r.get 26
  s11 : u.get 27 = r.get 27
  stack : ∀ j, d.top - 0xc8 ≤ j → ys j = st j
  digits : ∃ lo hi q t, LowerHex.Encoding base.toNat lo ∧
    LowerHex.Encoding limit.toNat hi ∧
    ys = (endAt d).output t ((startAt d).output q (rangeStack st d) lo) hi

abbrev RangeResult (b : BootConfig) := RangeResultAt .metadata (FrameMeta.trackedStart b) b.limit

end M0.Runtime.Format.Console

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def rangePoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := KA.fmtWrite+0x15a
  state f real rest := iprop%
    ∃ r xs m w u ys, ⌜Origin img i.config (i.tailStart k img f) n r xs m ∧
      Console.RangeResult i.config r (Console.childBytes r w xs) u ys ∧
      ReadOnly img (Node.Cpus.memory ys m)⌝ ∗
      (frame u ys m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

def rangeSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.logPrefix k (i.rangePoint (GF := GF) k img n) real σ (i.handoffFile k)

def rangeReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.logPrefix k (i.rangePoint (GF := GF) k img n) real state.m (state.m.regs (i.hart k))

end M0.Runtime.Input
