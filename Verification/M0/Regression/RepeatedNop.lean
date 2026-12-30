import Verification.M0.Regression.QueryLaunch
import M0.Certificates.Family.Queries.Independence
import M0.Certificates.Rejected
import M0.Certificates.Family.Queries.Nop

/-! The /chosen queries ignore the tail of the root, while the reservation
search loops over the padding. Its second FDT_NOP re-enters instruction
362 inside the existing [360,363) block. Keep that block intact and add
the single-instruction entry at the next shared table regeneration.
Then rerun both launches and retire the table-specific negative test. -/
namespace M0.QuerySuffix
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
open M0.Artifact (image)

/-- Equal final parser states for every possible 88-byte suffix, even
with simultaneous hardware edits. Validity of the reservation query or
of the full file still depends on what the suffix encodes. -/
theorem allBytes :
    ∃ a b, ∀ (ram : RamBank) (settings : List (Setting source)) (xs : List (Payloads.Update source))
        (value : Fin (256^suffix.size)),
      let base := Payloads.patch (Setting.applyAll ram settings) xs
      let dt := Edit.write base suffix.start suffix.size value
      Queries.Search.arguments.returned image dt args.blocks a ∧
      Queries.Search.initramfs.returned image dt rd.blocks b := by
  have inside : 40 ≤ suffix.start := by decide +kernel
  have before : 40 ≤ (bank source).start := by decide +kernel
  have bound : finish source ≤ source.size := by decide +kernel
  obtain ⟨a,chosen⟩ := args.replace (List.Mem.head _) inside before bound
  obtain ⟨b,initrd⟩ := rd.replace (List.Mem.head _) inside before bound
  exact ⟨a,b,fun r s p v => ⟨chosen r s p v,initrd r s p v⟩⟩

example (value : Fin (256^suffix.size)) :
    Fdt.be (Edit.write source suffix.start suffix.size value) suffix.start suffix.size = value :=
  Edit.read_write (by unfold Edit.packed; decide +kernel) _ _ _ (by decide +kernel) value.isLt

namespace Repeat
open M0.Early M0.Runtime.Reloc.Nop

theorem gap : program.lookup restart = none ∧ Mapped.codeOK image (code test) = true ∧
    image.codeLayout (code test) = true := by constructor; kernel_rfl; decide +kernel

local instance : Stack.Window := .deep

private def propose (p : Replay.Program) (c : Cut) (stop : PAddr) :
    Elab.Term.TermElabM Lean.Expr := do
  let mut q := c
  let mut cs := #[]
  for i in [:proposalBudget source.size] do
    let some (pc,s) := Reloc.step p (Discover.data image source) q.pc q.model
      | throwError "No transition at {q.pc} after {i} blocks"
    q := Cut.freeze pc s
    if pc == stop || i % 384 == 383 then cs := cs.push (i % 384 + 1,q)
    if pc == stop then
      logInfo m!"Reached {pc} after {i + 1} blocks"
      return toExpr cs.toList
  throwError "Exceeded proposal budget"

elab "repeat_trace%" : term => propose program (Reserve.start source) restart

def parts : List (Nat × Cut) := repeat_trace%
def entry := (parts.getLast?.getD (0,Reserve.start source)).2


-- The first two NOPs were handled by the main search. The loop checks
-- the remaining twenty without proposing a cut for each iteration.
def firstByte := BitVec.ofNat 64 (suffix.start + 8)
def bytesLeft := BitVec.ofNat 64 (suffix.size + 4)
def count := (suffix.size - 8) / 4

theorem many : Nop.valid (Discover.data image source) entry firstByte bytesLeft count := by
  have space : 4 * count + 4 ≤ bytesLeft.toNat := by decide +kernel
  have top : bytesLeft.toNat < 2^63 := by decide +kernel
  refine ⟨by kernel_rfl,by kernel_rfl,fun i => ⟨Nop.room space top i i.isLt,?_⟩⟩
  revert i
  unfold token
  decide +kernel

theorem stopBeforeEnd : ¬ Nop.valid (Discover.data image source) entry firstByte bytesLeft (count+1) := by
  intro ok
  have extraToken := (ok.2.2 ⟨count,by omega⟩).2
  revert extraToken
  unfold token
  decide +kernel

def resume := Nop.skip entry firstByte bytesLeft count

theorem route : Rejected.checked (Discover.data image source) Geometry.CollectStart.pc
    (· = entry) (Reserve.start source) parts := by
  repeat' refine Rejected.checked.cons (by as_aux_lemma => kernel_rfl) ?_
  exact (by kernel_rfl : Cut.freeze entry.pc entry.model = entry)

private theorem absent (c : Cut) (h : c = entry) :
    c.pc ≠ Geometry.CollectStart.pc ∧ program.lookup c.pc = none := by
  rw [h,many.1]
  exact ⟨by decide +kernel,gap.1⟩

theorem different : ¬ BootFile source ∧ BootFile target := by
  refine ⟨?_,launchFile⟩
  intro file
  have read : Runtime.discover source = some ⟨⟨0x80000000,0x08000000⟩,[0]⟩ := by kernel_rfl
  obtain ⟨c⟩ := file _ read (by decide)
  obtain ⟨_,⟨t,exec,ok⟩,_⟩ := c.tables
  apply (route.result absent).2 _ _ exec
  simp only [Reserve.empty,Reserve.answer,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.1

elab "repeat_tail%" : term => propose extended resume Geometry.CollectStart.pc

def tailParts : List (Nat × Cut) := repeat_tail%
def result := (tailParts.getLast?.getD (0,resume)).2

theorem tailRoute : Entry.checked extended (Discover.data image source) resume result tailParts := by
  repeat' refine Entry.checked.cons (by as_aux_lemma => kernel_rfl) ?_
  exact Eq.refl result

def steps := (parts.map Prod.fst).sum + (2 * count + (tailParts.map Prod.fst).sum)

theorem complete :
    Reloc.run extended (Discover.data image source) (Reserve.start source).pc
      (Reserve.start source).model steps = some (result.pc,result.model) ∧
    Reserve.empty result = true := by
  obtain ⟨c,path,rfl⟩ := (route.result absent).1
  exact ⟨Entry.append (Entry.preserve (extra := extra) gap.1 (Cut.correct path))
    (Entry.append (Nop.skip_ok Nop.dispatch many) tailRoute.result),
    by kernel_rfl⟩

/-- The entire reservation query uses only the original code rows.
Both the ambient bank and the concrete DTB address are parameters. -/
theorem reservationPath [Board] [BootWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx] (cpu : CPU) {cfg : MConf}
    (config : Mapped.Config (GF := GF) cfg) {ram : RamBank} (sub : ram.Within machine.ram)
    {e : Reloc.Env} {st : Early.Bytes} {frame : Early.Bytes → Early.Memory}
    (acc : Backing e (Discover.data image source) ram frame)
    (mem : Reloc.Match e st (Reserve.start source).model.cells) :
    ∃ z, Mapped.path (GF := GF) cpu cfg (Reserve.start source).pc
      (((Reserve.start source).model.atFrame e st frame).own cpu) program.rows
      Geometry.CollectStart.pc ((result.model.atFrame e z frame).own cpu) ∧
      Reloc.Match e z result.model.cells ∧ Allows (Discover.data image source) st z := by
  have dest : result.pc = Geometry.CollectStart.pc := by kernel_rfl
  rw [← dest]
  exact Entry.path cpu config sub acc mem covered complete.1

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for proof in [``allBytes,``gap,``different,``stopBeforeEnd,``complete,``reservationPath] do
    unless ← Archive.permitted allowed proof do throwError "{proof} added proof dependencies"

end Repeat
end M0.QuerySuffix
