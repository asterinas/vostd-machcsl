import M0.Code.Linked
import MachCSL.ArchSem
import MachCSL.BootRunFacts
import MachCSL.PmpTorDefs

/-! A particular SBI handoff to OSTD. Keep the reset model separate
from the assumed firmware actions. No secondary hart takes a step. -/

namespace M0
open MachCSL MachCSL.ArchSem LeanRV64D

/-- The loaded kernel must fit between the two firmware reservations. -/
def Image.fits (img : Image) (cfg : BootConfig := bootConfig) : Bool :=
  img.segments.all fun s => cfg.kernelFloor ≤ s.pa && s.pa + s.memsz ≤ cfg.dtb.toNat

private def localEvent : (e : MachCSL.ArchSem.Event) → StateT RegFile SailM (Sail.ArchSem.Effect.ret e)
  | .inl (.ok (.regRead r _)) => fun f => pure (f r, f)
  | .inl (.ok (.regWrite r _ v)) => fun f => pure ((), f.set r v)
  | .inl (.ok (.memWriteAnnounce q)) => fun f =>
    if q.numTag == 0 then pure ((), f) else throw .Unreachable
  | e => fun f => .impure e (fun v => pure (v, f))

abbrev Trace := SailM (Unit × RegFile)

private noncomputable def cycles : Nat → SailM Unit
  | 0 => pure ()
  | n+1 => do cycle false; cycles n

/-- Hart zero, supervisor mode, Bare translation, permissive PMP.
The firmware supplies the entry PC, hart id and a physical DTB pointer. -/
noncomputable def start (img : Image) (steps : Nat) : Trace :=
  Sail.ArchSem.FreeM.liftM localEvent (do
    initHart ⟨0, by decide⟩
    LeanRV64D.writeReg .pmpcfg_n (pmpcfgStart bootPmpcfg)
    LeanRV64D.writeReg .pmpaddr_n (pmpaddrStart bootPmpaddr)
    LeanRV64D.writeReg .menvcfg menvcfgS
    LeanRV64D.writeReg .cur_privilege .Supervisor
    LeanRV64D.writeReg .satp 0#64
    LeanRV64D.writeReg .PC (BitVec.ofNat 64 img.entry)
    LeanRV64D.writeReg .nextPC (BitVec.ofNat 64 img.entry)
    LeanRV64D.writeReg .x10 0#64
    LeanRV64D.writeReg .x11 dtb
    cycles steps) bootSeed

/-- Every fetch must be in the executable file-backed portion of an
identity-mapped load segment. Keep any data access visible to the caller. -/
private def fetch (img : Image) : Nat → Trace → Option Trace
  | 0, _ => none
  | fuel+1, .impure (.inl (.ok (.memRead q))) k => do
    guard (q.numTag == 0 && (q.size == 2 || q.size == 4) && akIfetch q.accessKind)
    let p := q.address.toNat
    guard (img.segments.any fun s => s.va == s.pa && (s.flags &&& 1) == 1 &&
      s.pa ≤ p && p + q.size ≤ s.pa + s.filesz)
    let w := readLE (fun n => (img.boot.byte n).toNat) p q.size
    fetch img fuel (k (.ok (BitVec.ofNat (8 * q.size) w, 0)))
  | _+1, m => some m

private def atPC (f : RegFile) (pc : Nat) : Bool :=
  f .PC == BitVec.ofNat 64 pc && f .cur_privilege == Privilege.Supervisor &&
  f .x10 == 0#64 && f .x11 == dtb && f .satp == 0#64

/-- One full Sail cycle. Any extra memory effect or exception fails the check. -/
noncomputable def Image.firstStep (img : Image) : Bool :=
  match start img 1 with
  | .impure (.inl (.ok (.memRead q))) k =>
    q.numTag == 0 && q.size == 4 && q.address.toNat == img.entry && akIfetch q.accessKind &&
    match k (.ok (BitVec.ofNat (8 * q.size) (img.word img.entry).toNat, 0)) with
    | .pure (_, f) => atPC f (img.entry + 4) && f .x5 == BitVec.ofNat 64 img.entry
    | _ => false
  | _ => false

/-- The first 11 instructions include the compressed operations and both
branches guarding the 2 MiB alignment and the 128 GiB bootstrap limit. -/
noncomputable def Image.bootChecks (img : Image) : Bool :=
  match fetch img 23 (start img 11) with
  | some (.pure (_, f)) =>
    atPC f (img.entry + 0x26) && f .x5 == BitVec.ofNat 64 img.entry &&
    f .x6 == 0x2000000000#64 && f .x7 == BitVec.ofNat 64 (img.segments.foldl (fun n s => max n (s.pa + s.memsz)) 0)
  | _ => false

/-- Stop at the first data write. Check its destination against a writable
segment and its value against the virtual address offset of this link. -/
noncomputable def Image.firstStore (img : Image) : Bool :=
  match fetch img 35 (start img 17) with
  | some (.impure (.inl (.ok (.memWrite q w _))) k) =>
    q.size == 8 && q.numTag == 0 && akPlain q.accessKind &&
    q.address == KA.highPA KA.loadedOffset && w.toNat == 0xffffffff00000000 &&
    (img.segments.any fun s => (s.flags &&& 2) == 2 &&
      s.pa ≤ q.address.toNat && q.address.toNat + 8 ≤ s.pa + s.memsz) &&
    match k (.ok ()) with
    | .pure (_, f) => atPC f (img.entry + 0x3e)
    | _ => false
  | _ => false

end M0
