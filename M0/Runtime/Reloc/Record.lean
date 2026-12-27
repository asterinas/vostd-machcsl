import M0.Runtime.Reloc.File
import M0.Runtime.Reloc.Run
import M0.DeviceTree.Node.Item

/-! Only the four checked read-only descriptor fields can be loaded
outside the stack, device tree and ELF spans. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def record (dt : File) (a : PAddr) : Load → Option Value
  | .ld =>
    if a = KA.deviceTree+0 then some (.ptr 0) else
    if a = KA.deviceTree+8 then some (.lit (Ascii.idx dt.size)) else none
  | .lwu =>
    if a = KA.deviceTree+28 then some (.lit ((BitVec.ofNat 32 (Fdt.word dt 12)).setWidth 64)) else
    if a = KA.deviceTree+48 then some (.lit ((BitVec.ofNat 32 (Fdt.word dt 32)).setWidth 64)) else none
  | _ => none

def raw (dt : File) (ro : Bytes) (writable : Nat → Bool) : Data :=
  ⟨Dtb.byte dt,dt.size,ro,writable,record dt⟩

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {e : Env} {ro : Bytes} {m : Memory} {bank : RamBank} {allow : Nat → Bool}

theorem rawExtra (base : e.base = Rust.linearVA pa)
    (reader : Node.Property.Reader bank m pa dt) : Extra e (raw dt ro allow) bank m := by
  intro st a op x hit
  have h := reader.data st
  change record dt a op = some x at hit
  cases op <;> rw [record] at hit <;> try cases hit
  case ld =>
    split at hit
    · subst a
      cases hit
      refine ⟨h.base.1,_,h.base.2,?_⟩
      change Rust.linearVA pa = e.base + (0 : PAddr)
      rw [base]
      exact (BitVec.add_zero _).symm
    split at hit
    · subst a; cases hit; exact ⟨h.size.1,_,h.size.2,rfl⟩
    cases hit
  case lwu =>
    split at hit
    · subst a; cases hit; exact ⟨h.start.1,_,h.start.2,rfl⟩
    split at hit
    · subst a; cases hit; exact ⟨h.bytes.1,_,h.bytes.2,rfl⟩
    cases hit

theorem rawAccess (i : Input machine dt pa fw) (base : e.base = Rust.linearVA pa)
    (inside : Stack.localBank.Within i.config.ram) (above : Stack.localBank.limit < pa.toNat)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (reader : Node.Property.Reader i.config.ram
      (Node.blob pa dt :: ⟨initRoPA,initRoSize,ro⟩ :: m) pa dt) :
    Access e (raw dt ro allow) i.config.ram (Node.blob pa dt :: ⟨initRoPA,initRoSize,ro⟩ :: m) := by
  have pos : e.base = location pa 0 := by rw [location,base]; simp
  have full : Slice dt 0 dt.size (Dtb.byte dt) := ⟨by simp,fun j _ => by simp⟩
  exact Access.file i pos full inside above mapped m (rawExtra base reader)

end M0.Runtime.Reloc
