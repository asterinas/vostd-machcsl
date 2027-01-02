import Verification.M0.ObservedSource
import Verification.M0
import Verification.M0.Automatic
import Verification.M0.Search.Virtual

/-! Run `lake lean tools/verify_m0.lean` from the repository root.
Lake builds the imported proofs. Set M0_OBSERVED_DTB to cache the selected
CPU path of an additional source for subsequent M0_TARGET_DTB inputs.
Check the files again here so a direct invocation detects stale artifacts. -/
open Lean M0

set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

private def readNat (s : String) : Option Nat := do
  let s := s.trimAscii.toString.toLower
  if !s.startsWith "0x" then return ← s.toNat?
  let digits := (s.drop 2).toString.toList
  guard (!digits.isEmpty)
  let mut acc := 0
  for c in digits do
    let d ← if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    acc := 16 * acc + d
  return acc

elab "request_nat% " key:str : term => do
  let some raw ← IO.getEnv key.getString | return toExpr (none : Option Nat)
  let some n := readNat raw
    | throwError "Expected a decimal or hexadecimal natural number for {key.getString}"
  return toExpr (some n)

private def hart : Option Nat := request_nat% "M0_BOOT_HART"
private def reserved : Option Nat := request_nat% "M0_FIRMWARE_BYTES"

open MachCSL M0.Runtime M0.FileChecks

private theorem requested [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
    FileChecks.CheckedPlan (GF := GF) FileChecks.dt hart reserved
      (replan FileChecks.dt FileChecks.plan hart reserved) :=
  checkedFile.report plan_eq hart reserved

private def checkInput (path : System.FilePath) (embedded : M0.File) : Elab.Command.CommandElabM Unit := do
  let actual := M0.File.pack (← IO.FS.readBinFile path)
  unless actual.size == embedded.size && actual.chunks == embedded.chunks do
    throwError "Stale verification input {path}. Run lake lean tools/verify_m0.lean"

private def hex (n : Nat) : String := "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower

private def allocationStop (pc : PAddr) : String :=
  if pc == KA.allocFailure then "at Result::unwrap_failed after an unsuccessful cache refill"
  else if pc == KA.balanceToLocal then "at the global-to-local pool transfer"
  else if pc == KA.balanceToGlobal then "at the local-to-global pool transfer"
  else if pc == Kspace.Table.AllocEntry.allocReturn then "at the return from the cache refill"
  else if pc == KA.memset then "at memset before the first write to a protected or unmapped page"
  else "at the allocator boundary"

private def boundaryText (b : BootConfig) (pc : PAddr) : String :=
  if pc == Runtime.Metadata.Borrow.Commit.panicPC then
    "at unwrap_failed after exhausting the early pools"
  else if pc == KA.mapPanic then
    "at panic_fmt because root slot 256 already points to a child when mapping a 512 GiB page"
  else if pc == KA.replaceEntry then
    "at replace_cur_entry with a vacant PTE for the first 1 GiB direct mapping"
  else if Kspace.Table.Boot.active b ∧ Kspace.Table.Boot.Writable (Kspace.Refill.block b) then
    let slot := Kspace.Table.Boot.stopSlot b
    s!"{allocationStop pc} while requesting root slot {slot} ({slot - 256} children installed)"
  else allocationStop pc

private def choice (mode : String) (tree : M0.File) (p : FileChecks.Proposal) :
    Option Runtime.DtbPlacement.Handoff → String
  | none => s!"{mode} has no solution for this hart request and reservation."
  | some s =>
    let b := p.resources.config tree s.pa p.fw
    let n := Input.descriptorCount b
    let total := FrameMeta.frameCount b.ram
    let advanced := decide (FileChecks.DirectReady b)
    let pc := if advanced then M0.Runtime.Late.Rcu.Monitor.Resize.checkpoint b else Input.kspacePC b
    let stop := if advanced then
        let leaves := Kspace.Table.Boot.Linear.count b
        let rest := b.limit.toNat % 2^30
        let base := Kspace.Table.Boot.Linear.Fill.childSlots b
        let slots := Kspace.Table.Boot.Linear.Fill.slots b
        let size := if rest >= 2^21 then "2 MiB" else "4 KiB"
        let tail := if rest == 0 then "" else s!" and {slots} × {size}" ++
          (if base == 0 then "" else s!" and {base} × 4 KiB")
        let level := (Kspace.Table.Boot.DescriptorMap.guard b).index + 1
        let bytes := (Kspace.Table.Boot.DescriptorMap.width b).width
        let left := (Kspace.Table.Boot.DescriptorMap.following b).bytes.toNat
        let count := ((Kspace.Table.Boot.DescriptorMap.length b).toNat - left) / bytes
        let stage := if left != 0 then
            s!"with {left} descriptor bytes left at the next mapping call"
          else if Kspace.Table.Boot.KernelStart.prepared b then
            s!"and {Kspace.Table.Boot.DescriptorMap.Regions.kernelLength.toNat / 4096} × 4 KiB kernel image pages, " ++
            "activating the permanent Sv48 table and acquiring the RCU Once, " ++
            (if b.harts ≤ 128 then "at SmallVec::resize for the inline RCU mask"
             else "entering SmallVec::try_grow for the RCU mask")
          else
            "and releasing the descriptor cursor, at the kernel subtable allocation request"
        s!"after installing {count} × {bytes}-byte descriptor mappings under a level-{level} lock " ++
          stage ++ ". " ++
          s!"The direct map covers {leaves} × 1 GiB{tail} through the physical limit"
      else if n < total then "before the first inaccessible store" else boundaryText b pc
    s!"{mode} can use hart {s.hid} with DTB at {hex s.pa.toNat}. " ++
      s!"The proof covers initialization of {n} of {total} frame descriptors " ++
      s!"and stops {stop} (PC {hex pc.toNat})."

private def report (path : System.FilePath) (tree : M0.File) (plan : Option FileChecks.Proposal) :
    Elab.Command.CommandElabM Unit := do
  match plan with
  | none => logInfo m!"Could not decode resources from {path}."
  | some p =>
    let r := p.resources
    if r.required.harts == 0 then
      logInfo m!"{path} has no enabled hart."
    else
      logInfo m!"{path} requires a hart count of at least {r.required.harts} and RAM covering [{hex r.ram.base}, {hex r.ram.limit})."
    if let some n := p.minimum then
      logInfo m!"The descriptor path RAM size bound for this base, enabled count and DTB length is {hex n} bytes. ID and firmware checks apply separately."
    if let some id := hart then logInfo m!"Requested boot hart {id}."
    logInfo m!"Using a firmware reservation of {hex p.fw} bytes on a compatible board."
    if p.supervisor.isNone then
      match DtbPlacement.chooseSpill Artifact.image tree r p.fw hart with
      | some s =>
        logInfo m!"Supervisor handoff can use hart {s.hid} with DTB at {hex s.pa.toNat}. AP copies cross 4 GiB. The proof stops at the first formatting call (PC {hex KA.fmtWrite.toNat})."
      | none => logInfo "No verified supervisor placement was found for this request."
    else
      logInfo (choice "Supervisor handoff" tree p p.supervisor)
    match p.supervisor, p.reset with
    | some s, some t =>
      if s.hid == t.hid && s.pa == t.pa then
        logInfo "The optional 23-instruction reset stub reaches the same ELF entry with these arguments."
      else
        logInfo (choice "Optional reset stub" tree p p.reset)
    | _, _ => logInfo (choice "Optional reset stub" tree p p.reset)
    if p.supervisor.isSome || p.reset.isSome then
      logInfo "The metadata logger returns and releases the serial lock. Firmware may reject the SBI byte requests."

run_cmd do
  let path ← Inputs.treePath
  checkInput ".lake/m0/m0.elf" Artifact.elf
  checkInput path FileChecks.dt
  let slots := FileChecks.cpuTable.rows.length
  logInfo m!"M0 checked against {path} (CPU slots = {slots}). The kernel proof starts at _start ({hex Bare.entryPC.toNat}) in supervisor mode and requires a valid firmware handoff and SBI service."
  if (← IO.getEnv "M0_TARGET_DTB").isNone then
    report path FileChecks.dt (replan FileChecks.dt FileChecks.plan hart reserved)

/-- An external target is embedded by this command, outside the cached
proof modules. Changing just the target leaves the source proof intact. -/
elab "check_m0_target" : command => do
  let some path ← IO.getEnv "M0_TARGET_DTB" | return
  let literal := Syntax.mkStrLit path
  let tree := mkIdent `externalTree
  let result := mkIdent `externalResult
  let plan := mkIdent `externalResultPlan
  let eq := mkIdent `externalResultPlan_eq
  let file := mkIdent `externalResultFile
  let selected := mkIdent `externalRequested
  let kernel := mkIdent `externalKernelSafety
  Elab.Command.elabCommand (← `(def $tree : M0.File := binary_file% $literal))
  if let some input ← IO.getEnv "M0_OBSERVED_DTB" then
    let src := mkIdent `M0.ObservedSource.tree
    let proof := mkIdent `M0.ObservedSource.profile
    unless (← getEnv).contains proof.getId do
      throwError "Missing observed proof for {input}. Run lake lean tools/verify_m0.lean"
    checkInput input (← Elab.Command.liftTermElabM (embedded src))
  Elab.Command.elabCommand (← `(verify_input $tree as $result))
  Elab.Command.elabCommand (← `(theorem $selected [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
      {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
      FileChecks.CheckedPlan (GF := GF) $tree hart reserved (replan $tree $plan hart reserved) :=
    BootFile.report $file $eq hart reserved))
  Elab.Command.elabCommand (← `(theorem $kernel [Board] [BootWindow] {hlc : Iris.HasLC}
      {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
      FileChecks.KernelSafety (GF := GF) $tree := FileChecks.kernelSafety $file))
  Elab.Command.elabCommand (← `(run_cmd do
    checkInput $literal $tree
    report $literal $tree (replan $tree $plan hart reserved)))
  let deps := (← Lean.collectAxioms selected.getId) ++ (← Lean.collectAxioms kernel.getId)
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "External proof added dependencies {extra}"

check_m0_target
