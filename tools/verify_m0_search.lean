import M0.Runtime.Reloc.Pattern.Discovery
import M0.Runtime.Reloc.Pattern.Sweep
import M0.Runtime.Reloc.Proposals
import MachCSL.Binary.Embed

/-! Strict coverage check for the searches in verify_m0_args.
The generator finds the actual loop boundaries in the linked execution.
The kernel checks every proposed series without an interpreter fallback.
The enclosing paths are certified separately by verify_m0_args. -/
namespace M0.SearchChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Pattern.Sweep

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)

elab "search_dtb%" : term => do
  let path := (← IO.getEnv "M0_ARGS_DTB").getD ".lake/m0/virt.dtb"
  MachCSL.Binary.embed path

def dt : File := search_dtb%

theorem memory : Family.discover image dt = true :=
  Pattern.Discovery.fits_ok (by kernel_rfl)

abbrev Case := Cut × Nat × Cut

private def sample [w : Stack.Window] (pick : Cut → SiteProof w)
    (d : Data) (start : Cut) (stop : PAddr) (passes : Nat) : Elab.Term.TermElabM Lean.Expr := do
  let some tree := Fdt.parse dt | throwError "invalid device tree"
  let slots := (tree.children.filter (·.named "cpu")).length
  let mask := Family.scanMask dt
  let compare := (← IO.getEnv "M0_REPLAY_SHARED") == some "1"
  let mut pc := start.pc
  let mut s := start.model
  let mut cpus := 0
  let mut cores := 0
  let mut total := 0
  let mut tests : Array Case := #[]
  for _ in [:200000] do
    if pc == stop then break
    match propose pick dt mask d pc s with
    | some (n,t) =>
      let c := Cut.freeze pc s
      let some (k,_) := suggest dt c | throwError "missing parameters"
      let some (Value.ptr a) := c.regs[18]? | throwError "missing input cursor"
      let some (Value.ptr b) := t.regs[11]? | throwError "missing output cursor"
      let count := (b.toNat - a.toNat) / k.width.toNat
      unless count > 0 && a.toNat + count*k.width.toNat == b.toNat do
        throwError "invalid iteration count"
      if k == .cpu then cpus := cpus+count else cores := cores+count
      if compare then
        let some raw := Family.advance mask d c n | throwError "raw execution failed"
        unless Pattern.ISA.same raw t do throwError "raw execution disagreed at {pc}"
      tests := tests.push (c,n,t)
      total := total+n
      pc := t.pc
      s := t.model
    | none =>
      let some (q,v) := Family.step mask d pc s | throwError "unsupported instruction at {pc}"
      pc := q
      s := v
  unless pc == stop && slots > 0 && cpus == passes*slots && cores == passes*slots do
    throwError "expected {passes} passes over {slots} slots, found {cpus} CPU and {cores} core visits"
  logInfo m!"shared {cpus} CPU and {cores} core visits in {tests.size} segments ({total} blocks)"
  return toExpr tests.toList

def Verified [Stack.Window] (d : Data) (xs : List Case) : Prop :=
  ∀ x ∈ xs, Family.advance (Family.scanMask dt) d x.1 x.2.1 = some x.2.2

theorem cons [w : Stack.Window] (pick : Cut → SiteProof w)
    {d : Data} {x : Case} {xs : List Case}
    (hit : series pick dt (Family.scanMask dt) d batchSize x.1 = some x.2)
    (rest : Verified d xs) : Verified d (x::xs) := by
  intro y h
  rcases List.mem_cons.mp h with rfl|tail
  · exact series_ok hit
  exact rest y tail

elab "chosen_cases%" : term =>
  sample shallow (Reloc.Args.data image dt) (Reloc.Args.start dt) M0.Args.returnPC 2

theorem chosen : Verified (Reloc.Args.data image dt) chosen_cases% := by
  repeat' refine cons shallow (by as_aux_lemma => kernel_rfl) ?_
  simp [Verified]

section
local instance : Stack.Window := Stack.Window.deep

elab "reserved_cases%" : term =>
  sample deep (Discover.data image dt) (Reserve.start dt) Geometry.CollectStart.pc 2

elab "initrd_cases%" : term =>
  sample deep (Reserve.initData image dt) Reserve.initStart Geometry.CollectEnd.pc 1

theorem reservations : Verified (Discover.data image dt) reserved_cases% := by
  repeat' refine cons deep (by as_aux_lemma => kernel_rfl) ?_
  simp [Verified]

theorem initramfs : Verified (Reserve.initData image dt) initrd_cases% := by
  repeat' refine cons deep (by as_aux_lemma => kernel_rfl) ?_
  simp [Verified]

end
end M0.SearchChecks
