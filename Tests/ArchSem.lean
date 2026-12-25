import MachCSL.Reference
import MachCSL.ArchSem
import MachCSL.BootRunFacts
import MachCSL.DecodeBridge
import MachCSL.PmpTorDefs
import MachCSL.Pte
import MachCSL.PtTree
import MachCSL.PteAtomic
import MachCSL.PteClass
import MachCSL.Superpage
import MachCSL.UTrigger

namespace Tests.ArchSem
open MachCSL MachCSL.ArchSem LeanRV64D.Functions
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/- Check the native hart relation separately from the single-hart driver. -/
example (cpu : CPU) (σ : MState) :
    hartStep cpu (do LeanRV64D.writeReg .x10 1#64; pure ()) σ (pure ()) (σ.setReg cpu .x10 1#64) :=
  Or.inl ⟨(), _, rfl, rfl, rfl⟩

example (cpu : CPU) (σ σ' : MState) (m : LeanRV64D.SailM Unit) :
    ¬ hartStep cpu (throw .Unreachable) σ m σ' := by
  exact id

example (cpu : CPU) (f : RegFile) (h : f .cur_privilege = .VirtualUser) :
    hartObsPriv cpu f .VirtualSupervisor =
      [.uExit cpu (f .vsatp) (f .vscause) (f .vsepc) (hartGprs f)] := by
  unfold hartObsPriv
  rw [h]
  rfl

/-- The test driver answers local register events and address announcements.
All other effects remain in the V2 tree for the assertions below. -/
private def localEvent : (e : Event) → StateT RegFile LeanRV64D.SailM (Sail.ArchSem.Effect.ret e)
  | .inl (.ok (.regRead r _)) => fun f => pure (f r, f)
  | .inl (.ok (.regWrite r _ v)) => fun f => pure ((), f.set r v)
  | .inl (.ok (.memWriteAnnounce q)) => fun f =>
    if q.numTag == 0 then pure ((), f) else throw .Unreachable
  | e => fun f => .impure e (fun v => pure (v, f))

private abbrev Trace := LeanRV64D.SailM (Unit × RegFile)

private def run (m : LeanRV64D.SailM Unit) : Trace :=
  Sail.ArchSem.FreeM.liftM localEvent m bootSeed

/-- Check the concrete boot witness on every hart. The power-on relation
also permits other initial files, so this check does not constrain them. -/
theorem reset_all :
    ∀ cpu : CPU, let f := bootLand cpu
      (f .PC == resetVector && f .nextPC == resetVector &&
       f .cur_privilege == LeanRV64D.Privilege.Machine && f .mhartid == bootHid cpu &&
       f .x10 == bootHid cpu && f .x11 == 0x1000#64 &&
       f .misa == resetMisa && f .mseccfg == 0#64 &&
       f .mie == 0#64 && f .mideleg == 0x1444#64 &&
       f .hstatus == 0x200000000#64 && f .htval == 0#64 && f .htinst == 0#64 &&
       (f .written_trigger_index).isNone &&
       !(bootPMA.isEmpty) && f .pma_regions == bootPMA && f .htif_tohost_base == none &&
       f .elp == 0#1 && f .senvcfg == 0#64 && f .mstateen0 == 0#64 && f .sstateen0 == 0#32) = true := by
  unfold CPU NCPU
  decide +kernel

example (cpu : CPU) : bootLand cpu .triggers = disabledTriggers := bootLand_triggers cpu

/-- Unlike the zero seed, a file with the machine software interrupt enabled
and supervisor interrupts delegated retains those bits through V2 reset. -/
theorem reset_nonzero_interrupts :
    let initial := (bootSeed.set .mie 0x8#64).set .mideleg 0x222#64
    (bootRun (bootProg 0#64) initial).map (fun (_, f) => (f .mie, f .mideleg)) =
      some (0x8#64, 0x1666#64) := by
  decide +kernel

section ResetAndReturn
open LeanRV64D

private abbrev cpu0 : CPU := ⟨0, by decide⟩

/-- The template agrees with the zero seed on both interrupt registers. -/
example (cpu : CPU) :
    bootLand cpu .mie = bootConf.mie ∧ bootLand cpu .mideleg = bootConf.mideleg :=
  bootLand_interrupts cpu

/-- The actual machine configuration can be recovered from every boot. -/
example (image : BootImage) (σ : MState) (h : bootFacts image σ) (cpu : CPU) :
    ∃ z : BootGarb, (bootConfOf z).mie = σ.regs cpu .mie ∧
      (bootConfOf z).mideleg = σ.regs cpu .mideleg := by
  obtain ⟨z, hz⟩ := bootFacts_bootConfOf h cpu
  exact ⟨z, by rw [hz]; exact ⟨rfl, rfl⟩⟩

private def nonzeroSeed : RegFile :=
  (((bootSeed.set .mie 0x8#64).set .mideleg 0x222#64).set .htval 1#64).set .htinst 2#64

/-- Construct the same configuration that mBoot quantifies over. -/
private def resetSnapshot (initial : RegFile) : Option (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=
  match hr : bootRun (bootProg (bootHid cpu0)) initial with
  | some ((), f) =>
    let h := resetRegsRun_of_run cpu0 initial f hr
    let c := bootConfOf (BootGarb.ofRegs f h.2)
    some (c.mie, c.mideleg, f .htval, f .htinst)
  | none => none

theorem reset_mutable_csrs :
    resetSnapshot nonzeroSeed = some (0x8#64, 0x1666#64, 1#64, 2#64) := by decide +kernel

example : hwVal .htval = none ∧ hwVal .htinst = none ∧
    Register.htval ∉ hwRegs ∧ Register.htinst ∉ hwRegs := by decide +kernel

theorem interrupt_overwrites_payload :
    (do
      let (_, f) ← bootRun (bootProg 0#64) nonzeroSeed
      let (_, g) ← bootRun (handle_interrupt .I_S_Timer .Supervisor) (f.set .cur_privilege .Supervisor)
      pure (g .htval, g .htinst)) = some (0#64, 0#64) := by decide +kernel

/- Replay the generated instructions one register event at a time. Observe
each node with hartObsM and independently apply the actual writes, including
nextPC. Unexpected effects, failed retirement and missing events fail the test. -/
private def runReturn : Nat → SailM Unit → MState → List Obs → Option (MState × List Obs)
  | 0, _, _, _ => none
  | n+1, m, σ, log =>
    let log' := log ++ hartObsM cpu0 m σ
    match m with
    | .pure () => some (σ, log')
    | .impure (.inl (.ok (.regRead r _))) k => runReturn n (k (σ.regs cpu0 r)) σ log'
    | .impure (.inl (.ok (.regWrite r _ v))) k => runReturn n (k ()) (σ.setReg cpu0 r v) log'
    | .impure (.inl (.ok .returnException)) k => runReturn n (k ()) σ log'
    | .impure (.inl (.ok (.printMessage _))) k => runReturn n (k ()) σ log'
    | _ => none

private def returnTarget (dest : Privilege) (m : SailM ExecutionResult) (f : RegFile) :
    Option (BitVec 64 × BitVec 64 × BitVec 64) := do
  let σ : MState := ⟨fun _ => f, ∅, [], fun _ => 0, fun _ => 0, fun _ => HRead.zero,
    fun _ => none, ⟨fun _ => default⟩, fun _ => DevRt.init, fun _ => none, fun _ => none⟩
  let code : SailM Unit := do
    let .Retire_Success () ← m | throw .Unreachable
    pure ()
  let (σ', [.uEnter _ root pc _]) ← runReturn 128 code σ [] | none
  guard (σ'.regs cpu0 .cur_privilege == dest)
  return (σ'.regs cpu0 .nextPC, pc, root)

private def returnRegs (p : Privilege) : RegFile :=
  let f := ((bootSeed.set .cur_privilege p).set .misa resetMisa).set .mstatus 0xA00000000#64
  let f := ((f.set .mepc 0x80001000#64).set .sepc 0x80002000#64).set .vsepc 0x80003000#64
  (f.set .satp 0x8000000000000001#64).set .vsatp 0x8000000000000002#64

theorem mret_m_to_u :
    returnTarget .User (execute_MRET ()) (returnRegs .Machine) =
      some (0x80001000#64, 0x80001000#64, 0x8000000000000001#64) := by decide +kernel

theorem sret_hs_to_vu :
    returnTarget .VirtualUser (execute_SRET ()) ((returnRegs .Supervisor).set .hstatus 0x200000080#64) =
      some (0x80002000#64, 0x80002000#64, 0x8000000000000002#64) := by decide +kernel

theorem sret_vs_to_vu :
    returnTarget .VirtualUser (execute_SRET ()) (returnRegs .VirtualSupervisor) =
      some (0x80003000#64, 0x80003000#64, 0x8000000000000002#64) := by decide +kernel

theorem sret_m_to_u :
    returnTarget .User (execute_SRET ()) (returnRegs .Machine) =
      some (0x80002000#64, 0x80002000#64, 0x8000000000000001#64) := by decide +kernel

theorem sret_m_to_vu :
    returnTarget .VirtualUser (execute_SRET ()) ((returnRegs .Machine).set .hstatus 0x200000080#64) =
      some (0x80002000#64, 0x80002000#64, 0x8000000000000002#64) := by decide +kernel

theorem mret_m_to_vu :
    returnTarget .VirtualUser (execute_MRET ()) ((returnRegs .Machine).set .mstatus 0x8A00000000#64) =
      some (0x80001000#64, 0x80001000#64, 0x8000000000000002#64) := by decide +kernel

theorem sret_hs_to_u_aligned :
    returnTarget .User (execute_SRET ()) ((returnRegs .Supervisor).set .sepc 0x80002003#64) =
      some (0x80002002#64, 0x80002002#64, 0x8000000000000001#64) := by decide +kernel

/- The register-write observer also agrees with the generated EPC
selection on arbitrary files, without running a particular instruction. -/
theorem mret_register_target (cpu : CPU) (f : RegFile) (h : f .cur_privilege = .Machine) :
    (bootRun (prepare_xret_target .Machine) f).map (fun (pc, _) =>
      [Obs.uEnter cpu (f .satp) pc (hartGprs f)]) = some (hartObsW cpu f .cur_privilege .User) := by
  change (bootRun (align_pc (f .mepc)) f).map _ = some (hartObsPriv cpu f .User)
  rw [align_pc_xretPC]
  simp only [hartObsPriv, privUser, h, uEnterOf]
  rfl

theorem sret_hs_register_target (cpu : CPU) (f : RegFile) (h : f .cur_privilege = .Supervisor) :
    (bootRun (prepare_xret_target .Supervisor) f).map (fun (pc, _) =>
      [Obs.uEnter cpu (f .vsatp) pc (hartGprs f)]) = some (hartObsW cpu f .cur_privilege .VirtualUser) := by
  change (bootRun (align_pc (f .sepc)) f).map _ = some (hartObsPriv cpu f .VirtualUser)
  rw [align_pc_xretPC]
  simp only [hartObsPriv, privUser, h, uEnterOf]
  rfl

end ResetAndReturn

private def supply (pc : BitVec 64) (insn : BitVec 32) (m : Trace) (next : Trace → Bool) : Bool :=
  match m with
  | .impure (.inl (.ok (.memRead q))) k =>
      q.size == 4 && q.numTag == 0 && q.address == pc && akIfetch q.accessKind &&
      next (k (.ok (BitVec.ofNat (8 * q.size) insn.toNat, 0)))
  | _ => false

noncomputable def cycleOK : Bool :=
  supply resetVector 0x00100513#32 (run (do initHart ⟨0, by decide⟩; cycle false)) fun
    | .pure (_, f) => f .x10 == 1#64 && f .PC == 0x80000004#64
    | .impure _ _ => false

theorem first_step : cycleOK = true := by decide +kernel

/-- Check the two instruction fetches, store and load in order.
The response to LD comes from the value sent by SD. -/
noncomputable def storeLoadOK : Bool :=
  let m := run (do
    initHart ⟨0, by decide⟩
    LeanRV64D.writeReg .x5 resetVector
    LeanRV64D.writeReg .x6 0x0123456789abcdef#64
    cycle false
    cycle false)
  -- sd x6, 8(x5)
  supply resetVector 0x0062b423#32 m fun
    | .impure (.inl (.ok (.memWrite q w _))) k =>
      q.size == 8 && q.numTag == 0 && q.address == 0x80000008#64 &&
      akPlain q.accessKind && w.toNat == 0x0123456789abcdef &&
      -- ld a0, 8(x5)
      supply 0x80000004#64 0x0082b503#32 (k (.ok ())) fun
        | .impure (.inl (.ok (.memRead q'))) k' =>
          q'.size == 8 && q'.numTag == 0 && q'.address == 0x80000008#64 &&
          akPlain q'.accessKind &&
          match k' (.ok (BitVec.ofNat (8 * q'.size) w.toNat, 0)) with
          | .pure (_, f) => f .x10 == 0x0123456789abcdef#64 && f .PC == 0x80000008#64
          | _ => false
        | _ => false
    | _ => false

theorem store_load : storeLoadOK = true := by decide +kernel

/-- Answer one untagged S-stage page-table read. -/
private def pteAt (pa word : BitVec 64) (m : Trace) (next : Trace → Bool) : Bool :=
  match m with
  | .impure (.inl (.ok (.memRead q))) k =>
    q.size == 8 && q.numTag == 0 && q.address == pa && LeanRV64D.ak_is_ttw q.accessKind &&
    next (k (.ok (BitVec.ofNat (8 * q.size) word.toNat, 0)))
  | _ => false

/-- Keep VPN[2:0] identical and change the upper indices. The new root
pages are above the data page so the bottom three tables can be shared. -/
private def testPC : PagingMode → BitVec 64
  | .sv39 => 0x40001000#64
  | .sv48 => 0xffff810040001000#64
  | .sv57 => 0xff03810040001000#64

private def testRoot : PagingMode → BitVec 44
  | .sv39 => 0x80001#44
  | .sv48 => 0x80005#44
  | .sv57 => 0x80006#44

private def branch (base : BitVec 44) (slot : BitVec 9) (child : PTree) : PTree :=
  .node base (fun i => if i = slot then kPtr child.base else 0#64)
    (fun i => if i = slot then some child else none)

/-- The same high-half path in the logical tree. -/
private def testTree (mode : PagingMode) : PTree :=
  let leaf := PTree.node 0x80003#44
    (fun i => if i = 1#9 then kLeaf 0x80000#44 .rx 0#1 0#1 else 0#64) (fun _ => none)
  let bottom := branch 0x80001#44 1#9 (branch 0x80002#44 0#9 leaf)
  let four := branch 0x80005#44 0x102#9 bottom
  match mode with
  | .sv39 => bottom
  | .sv48 => four
  | .sv57 => branch 0x80006#44 0x103#9 four

theorem mapped_path (mode : PagingMode) :
    mode.canonical (testPC mode) ∧
    mode.maps (testTree mode) (mode.vpnOf (testPC mode)) 0x80003008#64 0x80000#44 .rx := by
  cases mode <;> exact ⟨rfl, 0#1, 0#1, rfl⟩

/-- Changing just the highest index must miss the path, including the
fifth page in Sv57. -/
example : PagingMode.sv48.blocks (testTree .sv48) (PagingMode.sv48.vpnOf (testPC .sv39)) := rfl
example : PagingMode.sv57.blocks (testTree .sv57) (PagingMode.sv57.vpnOf (testPC .sv48)) := rfl

private noncomputable def pagedCycle (mode : PagingMode) (pc : BitVec 64)
    (priv : LeanRV64D.Privilege := .Supervisor) : Trace :=
  run (do
    initHart ⟨0, by decide⟩
    LeanRV64D.writeReg .pmpcfg_n (pmpcfgStart bootPmpcfg)
    LeanRV64D.writeReg .pmpaddr_n (pmpaddrStart bootPmpaddr)
    LeanRV64D.writeReg .menvcfg menvcfgS
    LeanRV64D.writeReg .cur_privilege .Supervisor
    let _ ← write_CSR 0x180#12 (mode.satp (testRoot mode))
    LeanRV64D.writeReg .cur_privilege priv
    LeanRV64D.writeReg .PC pc
    LeanRV64D.writeReg .nextPC pc
    LeanRV64D.writeReg .x5 (pc + 0x1000#64)
    LeanRV64D.writeReg .x6 0x0123456789abcdef#64
    cycle false)

private def toLevelOne (mode : PagingMode) (m : Trace) (next : Trace → Bool) : Bool :=
  let upper := fun m next => pteAt 0x80005810#64 (kPtr 0x80001#44) m next
  let front : Trace → (Trace → Bool) → Bool := match mode with
    | .sv39 => fun m next => next m
    | .sv48 => upper
    | .sv57 => fun m next => pteAt 0x80006818#64 (kPtr 0x80005#44) m fun m => upper m next
  front m fun m =>
  pteAt 0x80001008#64 (kPtr 0x80002#44) m next

private def pointers (mode : PagingMode) (m : Trace) (next : Trace → Bool) : Bool :=
  toLevelOne mode m fun m =>
  pteAt 0x80002000#64 (kPtr 0x80003#44) m next

private def pteUpdate (pa expected word : BitVec 64) (m : Trace) (next : Trace → Bool) : Bool :=
  match m with
  | .impure (.inl (.ok (.memWrite q w _))) k =>
    q.size == 8 && q.numTag == 0 && q.address == pa &&
    LeanRV64D.ak_is_ttw q.accessKind && pteExpected q.accessKind == some expected &&
    w.toNat == word.toNat && next (k (.ok ()))
  | _ => false

/-- Use two VPNs in one 2 MiB leaf, 64 base pages apart. They have
the same direct-mapped TLB index. Only the initial access may walk
or set A, and the hit must return a different physical address. -/
noncomputable def superpageFetch (mode : PagingMode) : Bool :=
  let pc := testPC mode
  toLevelOne mode (pagedCycle mode pc) fun m =>
  pteAt 0x80002000 (kLeaf 0x80400 .rx 0 0) m fun m =>
  pteUpdate 0x80002000 (kLeaf 0x80400 .rx 0 0) (kLeaf 0x80400 .rx 1 0) m fun m =>
  supply 0x80401000 0x00100513 m fun
    | .pure (_, f) =>
      let pc' := pc + 0x40000
      let next : Trace := Sail.ArchSem.FreeM.liftM localEvent (cycle false)
        ((f.set .PC pc').set .nextPC pc')
      f .PC == pc + 4 && f .x10 == 1#64 &&
      supply 0x80441000 0x00200513 next fun
        | .pure (_, g) => g .PC == pc' + 4 && g .x10 == 2#64
        | _ => false
    | _ => false

theorem superpage_hit (mode : PagingMode) : superpageFetch mode = true := by
  cases mode <;> decide +kernel

/-- A store through a bootstrap-style RWX leaf sets D on the original
word. Its physical destination includes the offset of the second VPN. -/
noncomputable def superpageStore (mode : PagingMode) : Bool :=
  let leaf := mkPte 0x80400 0x4f
  toLevelOne mode (pagedCycle mode (testPC mode)) fun m =>
  pteAt 0x80002000 leaf m fun m =>
  supply 0x80401000 0x0062b423 m fun m =>
  toLevelOne mode m fun m =>
  pteAt 0x80002000 leaf m fun m =>
  pteUpdate 0x80002000 leaf (mkPte 0x80400 0xcf) m fun
    | .impure (.inl (.ok (.memWrite q w _))) k =>
      q.address == 0x80402008#64 && q.size == 8 && akPlain q.accessKind &&
      w.toNat == 0x0123456789abcdef &&
      match k (.ok ()) with
      | .pure (_, f) => f .PC == testPC mode + 4
      | _ => false
    | _ => false

theorem superpage_store (mode : PagingMode) : superpageStore mode = true := by
  cases mode <;> decide +kernel

/-- One PTE read suffices even for an access at a nonzero offset in a
root leaf (1 GiB, 512 GiB or 256 TiB). Check the actual Sail fill. -/
noncomputable def rootLeafFetch (mode : PagingMode) : Bool :=
  let pc := 0x80026000#64
  let vpn := mode.vpnOf pc
  let addr := pteAddr (testRoot mode) (vpnIdx vpn mode.rootLevel)
  let base : BitVec 44 := if mode = .sv39 then 0x80000 else 0
  let leaf := kLeaf base .rx 1 0
  pteAt addr leaf (pagedCycle mode pc) fun m =>
  supply pc 0x00100513 m fun
    | .pure (_, f) =>
      f .PC == pc + 4 && f .x10 == 1#64 &&
      (f .tlb)[tlbHash vpn]'(tlbHash_lt vpn) ==
        some (pageEntry mode.rootLevel vpn 0x80026 leaf addr)
    | _ => false

theorem root_leaf_fetch (mode : PagingMode) : rootLeafFetch mode = true := by
  cases mode <;> decide +kernel

/-- User fetch sets A on a 2 MiB leaf. A load populates a different
TLB slot for the same leaf. A store through that slot must re-walk,
update D on the original PTE and use the data VPN's offset. -/
noncomputable def userPageStore (mode : PagingMode) : Bool :=
  let pc := testPC mode
  let pte := 0x80002000#64
  let initial := mkPte 0x80400 0x1f
  let accessed := mkPte 0x80400 0x5f
  let dirty := mkPte 0x80400 0xdf
  toLevelOne mode (pagedCycle mode pc .User) fun m =>
  pteAt pte initial m fun m =>
  pteUpdate pte initial accessed m fun m =>
  supply 0x80401000 0x0082b503 m fun m =>
  toLevelOne mode m fun m =>
  pteAt pte accessed m fun
    | .impure (.inl (.ok (.memRead q))) k =>
      q.address == 0x80402008#64 && q.size == 8 && akPlain q.accessKind &&
      match k (.ok (0, 0)) with
      | .pure (_, f) =>
        let next : Trace := Sail.ArchSem.FreeM.liftM localEvent (cycle false) f
        supply 0x80401004 0x0062b423 next fun m =>
        toLevelOne mode m fun m =>
        pteAt pte accessed m fun m =>
        pteUpdate pte accessed dirty m fun
          | .impure (.inl (.ok (.memWrite r w _))) k' =>
            r.address == 0x80402008#64 && r.size == 8 && akPlain r.accessKind &&
            w.toNat == 0x0123456789abcdef &&
            match k' (.ok ()) with
            | .pure (_, g) => g .PC == pc + 8 && g .cur_privilege == LeanRV64D.Privilege.User
            | _ => false
          | _ => false
      | _ => false
    | _ => false

theorem user_page_store (mode : PagingMode) : userPageStore mode = true := by
  cases mode <;> decide +kernel

/-- An executable supervisor leaf denies a U-mode fetch even with A
clear. The permission fault precedes both A/D maintenance and fetch. -/
noncomputable def userPageDenied (mode : PagingMode) : Bool :=
  let pc := testPC mode
  toLevelOne mode (pagedCycle mode pc .User) fun m =>
  pteAt 0x80002000 (kLeaf 0x80400 .rx 0 0) m fun
    | .pure (_, f) => f .mcause == 12#64 && f .mepc == pc
    | _ => false

theorem user_page_denied (mode : PagingMode) : userPageDenied mode = true := by
  cases mode <;> decide +kernel

/-- A nonzero low PPN bit must fault before any A/D write or fetch. -/
noncomputable def misalignedLeaf (mode : PagingMode) : Bool :=
  toLevelOne mode (pagedCycle mode (testPC mode)) fun m =>
  pteAt 0x80002000 (kLeaf 0x80001 .rx 0 0) m fun
    | .pure (_, f) => f .mcause == 12#64 && f .mepc == testPC mode
    | _ => false

theorem superpage_misaligned (mode : PagingMode) : misalignedLeaf mode = true := by
  cases mode <;> decide +kernel

example : PagingMode.sv48.resolvePage (fun _ => mkPte 0x80001 0xcf) 0x80000 0 = none := by
  decide +kernel

/-- The largest Sv57 leaf skips four levels and preserves 48 offset bits. -/
example : (PagingMode.sv57.resolvePage (fun _ => mkPte 0x1000000000 0xcf) 1 0xabcdef012345).map
    (fun l => l.physical 0xabcdef012345) = some 0x1abcdef012345 := by decide +kernel

/-- Map each test PC to physical 0x80000000. The leaf starts
with A clear. The walker must set A before fetching ADDI. -/
noncomputable def fetchOK (mode : PagingMode) : Bool :=
  pointers mode (pagedCycle mode (testPC mode)) fun m =>
  pteAt 0x80003008#64 (kLeaf 0x80000#44 .rx 0#1 0#1) m fun m =>
  pteUpdate 0x80003008#64 0x2000000b#64 (kLeaf 0x80000#44 .rx 1#1 0#1) m fun m =>
  supply resetVector 0x00100513#32 m fun
    | .pure (_, f) => f .x10 == 1#64 && f .PC == testPC mode + 4#64
    | _ => false

theorem paged_walk (mode : PagingMode) : fetchOK mode = true := by
  cases mode <;> decide +kernel

/-- SD to a second page must set A and D before the data write. -/
noncomputable def storeOK (mode : PagingMode) : Bool :=
  pointers mode (pagedCycle mode (testPC mode)) fun m =>
  pteAt 0x80003008#64 (kLeaf 0x80000#44 .rx 1#1 0#1) m fun m =>
  supply resetVector 0x0062b423#32 m fun m =>
  pointers mode m fun m =>
  pteAt 0x80003010#64 (kLeaf 0x80004#44 .rw 0#1 0#1) m fun m =>
  pteUpdate 0x80003010#64 0x20001007#64 (kLeaf 0x80004#44 .rw 1#1 1#1) m fun
    | .impure (.inl (.ok (.memWrite q w _))) k =>
      q.size == 8 && q.numTag == 0 && q.address == 0x80004008#64 &&
      akPlain q.accessKind && w.toNat == 0x0123456789abcdef &&
      match k (.ok ()) with
      | .pure (_, f) => f .PC == testPC mode + 4#64
      | _ => false
    | _ => false

theorem paged_store (mode : PagingMode) : storeOK mode = true := by
  cases mode <;> decide +kernel

/-- LD fills the data TLB with A set and D clear. The following SD must
re-read the mapping before setting D. Removing the mapping must fault and
must never cause the cached entry to be written back. -/
noncomputable def cachedStore (mode : PagingMode) (unmapped : Bool) : Bool :=
  pointers mode (pagedCycle mode (testPC mode)) fun m =>
  pteAt 0x80003008#64 (kLeaf 0x80000#44 .rx 1#1 0#1) m fun m =>
  supply resetVector 0x0082b503#32 m fun m =>
  pointers mode m fun m =>
  pteAt 0x80003010#64 0x20001007#64 m fun m =>
  pteUpdate 0x80003010#64 0x20001007#64 0x20001047#64 m fun
    | .impure (.inl (.ok (.memRead q))) k =>
      q.address == 0x80004008#64 && q.size == 8 &&
      match k (.ok (0, 0)) with
      | .pure (_, f) =>
        let next : Trace := Sail.ArchSem.FreeM.liftM localEvent (cycle false) f
        supply 0x80000004#64 0x0062b423#32 next fun m =>
        pointers mode m fun m =>
        if unmapped then
          pteAt 0x80003010#64 0#64 m fun
            | .pure (_, g) => g .mcause == 15#64 && g .mepc == testPC mode + 4#64
            | _ => false
        else
          pteAt 0x80003010#64 0x20001047#64 m fun m =>
          pteUpdate 0x80003010#64 0x20001047#64 0x200010c7#64 m fun
            | .impure (.inl (.ok (.memWrite r w _))) _ =>
              r.address == 0x80004008#64 && r.size == 8 &&
              akPlain r.accessKind && w.toNat == 0x0123456789abcdef
            | _ => false
      | _ => false
    | _ => false

theorem cached_store_rewalk (mode : PagingMode) : cachedStore mode false = true := by
  cases mode <;> decide +kernel
theorem cached_store_unmapped (mode : PagingMode) : cachedStore mode true = true := by
  cases mode <;> decide +kernel

/-- A non-executable leaf must raise an instruction page fault before fetch. -/
noncomputable def faultOK (mode : PagingMode) : Bool :=
  pointers mode (pagedCycle mode (testPC mode)) fun m =>
  pteAt 0x80003008#64 (kLeaf 0x80000#44 .rw 1#1 0#1) m fun
    | .pure (_, f) => f .mcause == 12#64 && f .mepc == testPC mode
    | _ => false

theorem paged_fault (mode : PagingMode) : faultOK mode = true := by
  cases mode <;> decide +kernel

/-- With just the sign bit set, the VA is noncanonical. No page-table
read, memory write or fetch may precede the instruction page fault. -/
noncomputable def noncanonicalFault (mode : PagingMode) : Bool :=
  let pc := BitVec.ofNat 64 (2 ^ (mode.width - 1))
  match pagedCycle mode pc with
  | .pure (_, f) => f .mcause == 12#64 && f .mepc == pc
  | _ => false

theorem noncanonical_fault (mode : PagingMode) : noncanonicalFault mode = true := by
  cases mode <;> decide +kernel

/-- A collision in the 64-slot TLB cannot discard the upper VPN bits. -/
example : let m := PagingMode.sv57
    let a := m.vpnOf (testPC .sv48)
    let b := m.vpnOf (testPC .sv57)
    tlbHash a = tlbHash b ∧ a ≠ b ∧
      match_TLB_Entry (tlbEntryOf 0#16 a 0#44 0#64 0#64) 0#16 0#14
        (sign_extend (m := 47) b) .S_Stage = false := by
  decide +kernel

example : LeanRV64D.ak_is_ttw (.AK_Read (.Read_plain, .Load .PageTableEntry)) = true := rfl
example : akIfetch (.AK_Read (.Read_ifetch, .InstructionFetch ())) = true := rfl
example : let k := LeanRV64D.access_kind.AK_Read (.Read_RISCV_reserved_acquire,
    .LoadReserved (true, false, .Data))
  akExcl k = true ∧ akAcq k = true := ⟨rfl, rfl⟩

def addi : LeanRV64D.instruction := .ITYPE (1#12, .Regidx 0#5, .Regidx 10#5, .ADDI)

theorem decode_addi : runRead drefM (ext_decode 0x00100513#32) = some (addi, true) := by
  with_unfolding_all rfl

theorem execute_addi : execute addi =
    (LeanRV64D.writeReg .x10 1#64 >>= fun _ => pure (.Retire_Success ())) := by rfl

theorem fetch_word :
    from_bytes_le (Sail.bitvec_to_vecbytes (n := 4) 0x00100513#32) = 0x00100513#32 := by
  decide +kernel

example : Sail.vecbytes_to_bitvec (to_bytes_le (n := 8) 0x0123456789abcdef#64) =
    0x0123456789abcdef#64 := by decide +kernel

/-- Native Iris proof of physical fetch, decode and execution, returning
ownership of the updated destination register and the configuration. -/
theorem wp_addi {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    (cpu : CPU) (pa : PAddr) (c : MConf) (dq : DFrac) (old : BitVec 64)
    (Φ : LeanRV64D.ExecutionResult → IProp GF) :
    imgBytes pa 4 0x00100513#32 ∗ mConf cpu dq c ∗ LeanRV64D.Register.x10 ↦ᵣ[cpu] old ∗
    ▷ ▷ ▷ (imgBytes pa 4 0x00100513#32 -∗ mConf cpu dq c -∗
      LeanRV64D.Register.x10 ↦ᵣ[cpu] 1#64 -∗ Φ (.Retire_Success ()))
    ⊢ swp cpu (do
      let (w, _) ← read_ram .Read_ifetch (.InstructionFetch ()) (.Physaddr pa) 4 false
      execute (← ext_decode w)) Φ := by
  iintro ⟨Hb, Hc, Hr, HΦ⟩
  iapply swp_bind
  iapply wp_fetch_ram cpu pa 4 0x00100513#32
  iframe Hb
  inext
  iintro H
  isimp only [fetch_word]
  iapply swp_bind
  iapply decodes32_bridge cpu dq c _ addi decode_addi (fun i => swp cpu (execute i) Φ)
  iframe Hc
  inext
  iintro Hc
  isimp only [execute_addi]
  iapply swp_writeReg_bind cpu .x10 old 1#64 (Or.inl (by decide))
  iframe Hr
  inext
  iintro Hr
  iapply swp_ret
  iapply HΦ $$ H Hc Hr

#print axioms reset_all
#print axioms decode_addi
#print axioms MachCSL.ArchSem.wp_read_ram

/- With Svrsw60t59b enabled, a valid pointer can carry both software
bits. Setting a reserved bit or the N bit still invalidates the pointer. -/
example : uwkInv 0x1800000020000001#64 = false ∧
    uwkInv 0x1c00000020000001#64 = true ∧
    uwkInv 0x9800000020000001#64 = true := by decide +kernel

/- A store and a load have both read the same writable PTE. The store
wins. The only possible next step for the stale load is its saved read. -/
private abbrev slot : PAddr := 0x80003010#64
private abbrev reader : CPU := ⟨0, by decide⟩
private abbrev writer : CPU := ⟨1, by decide⟩

theorem stale_load_after_store (s : MState) (free : ∀ c, s.resv c = none)
    (prior : s.mem.topBytes slot 8 0x20001007#64)
    (p : WalkRead) (point : s.walk reader = some p) (addr : p.addr = slot) (size : p.size = 8)
    (ks kl : Except Unit Unit → LeanRV64D.SailM Unit) :
    let s₁ := s.publishPte writer slot 8 0x200010c7#64
    hartStep writer (write (.AK_PTE_CAS 0x20001007#64) slot 8 0x200010c7#64 >>= ks)
      s (ks (.ok ())) s₁ ∧
    (s₁.mem[slot]?).bind Hist.top = some 0xc7#8 ∧
    ∀ m s₂, hartStep reader (write (.AK_PTE_CAS 0x20001007#64) slot 8 0x20001047#64 >>= kl)
      s₁ m s₂ ↔ m = p.resume ∧ s₂ = s₁ := by
  intro s₁
  have ram : ramBytes slot 8 := by
    have h : ∀ j : Fin 8, inRam (slot + BitVec.ofNat 64 j.val) 1 := by decide +kernel
    exact fun j hj => h ⟨j,hj⟩
  have noResv (c : CPU) : ¬ othersReserve s.resv c slot 8 := by
    rintro ⟨j, _, r, e, _⟩
    rw [free] at e
    cases e
  have keep : s₁.resv = s.resv :=
    publishPte_preserves_reservation _ _ _ _ _ (by simp [free])
  have checkpoint : s₁.walk reader = some p := by
    change updCpu s.walk writer none reader = some p
    simpa only [updCpu, ite_eq_right (show reader ≠ writer by decide)] using point
  have dirty : (s₁.mem[slot]?).bind Hist.top = some 0xc7#8 := by
    change ((s.mem.writeBytes slot 8 0x200010c7#64 (s.top + 1) (hartAgent writer))[slot]?).bind Hist.top = _
    simp only [FlatMem.writeBytes, show List.range 8 = [0,1,2,3,4,5,6,7] from rfl,
      List.foldl_cons, List.foldl_nil]
    repeat rw [FlatMem.push_get?_ne _ _ _ _ (by decide)]
    rw [show slot + BitVec.ofNat 64 0 = slot from rfl, FlatMem.push_get?_eq]
    rfl
  have stale : ¬ s₁.mem.topBytes slot 8 0x20001007#64 := by
    intro h
    have old : (s₁.mem[slot]?).bind Hist.top = some 0x07#8 := h 0 (by decide)
    rw [dirty] at old
    contradiction
  refine ⟨?_, dirty, ?_⟩
  · rw [hartStep_pte _ _ _ _ _ _ _ _ _ (Or.inr rfl) (by decide) ram (noResv writer)]
    exact Or.inl ⟨prior, rfl, rfl⟩
  · intro m s₂
    have hfree : ¬ othersReserve s₁.resv reader slot 8 := keep.symm ▸ noResv reader
    rw [hartStep_pte _ _ _ _ _ _ _ _ _ (Or.inr rfl) (by decide) ram hfree]
    constructor
    · rintro (⟨eq, _⟩ | ⟨_, hs, q, hq, _, _, hm⟩)
      · exact (stale eq).elim
      · rw [checkpoint] at hq
        cases hq
        exact ⟨hm, hs⟩
    · rintro ⟨rfl, rfl⟩
      exact Or.inr ⟨stale, rfl, p, checkpoint, addr, size, rfl⟩

/-- The live thread carries the restart point. Even if the shared state
contains an unrelated record, retry resumes this thread's own read. -/
theorem stale_update_resumes_own_read (g g' : GState) (gen : Nat) (cpu : CPU)
    (p : WalkRead) (old new : BitVec 64) (k : Except Unit Unit → LeanRV64D.SailM Unit)
    (obs : List Obs) (e : Expr) (forks : List Expr)
    (live : threadLive g gen) (aligned : p.addr.toNat % 8 = 0) (ram : ramBytes p.addr 8)
    (free : ¬ othersReserve g.m.resv cpu p.addr 8) (stale : ¬ g.m.mem.topBytes p.addr 8 old)
    (step : primStep (.hart gen cpu (write (.AK_PTE_CAS old) p.addr 8 new >>= k) (some p), g)
      obs (e, g', forks)) :
    forks = [] ∧ e = .hart gen cpu p.resume (some p) ∧ g' = g.withPoint cpu (some p) := by
  rcases step with ⟨rfl, ⟨_, _, m', σ', rfl, hs, rfl⟩ | ⟨dead, _⟩⟩
  · obtain ⟨rfl, q, hq, _, _, rfl⟩ := stale_pte_restarts cpu (g.withPoint cpu (some p)).m
      σ' p.addr old new k m' aligned ram free stale hs
    have here : (g.withPoint cpu (some p)).m.walk cpu = some p := by
      simp [updCpu]
    rw [here] at hq
    cases hq
    exact ⟨rfl, by rw [here], rfl⟩
  · exact (dead live).elim

end Tests.ArchSem
