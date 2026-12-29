import M0.DeviceTree.CPU.Reject

/-! Exercise the single-hart skip and both sides of a pointer-table
page boundary. The large example instantiates the symbolic execution
theorem, so testing does not require replaying hundreds of thousands
of blocks or generating a large device tree. -/

namespace Tests.M0.Allocation
open MachCSL LeanRV64D _root_.M0 M0.Runtime M0.Runtime.Allocation M0.Early

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

private def config (n : Nat) := { bootConfig with harts := n }

example : tableBytes (config 1) = 0 ∧ Input.Tail.apSize (config 1) = 0 ∧
    requestPC (config 1) = skipPC ∧ blocks (config 1) = 7 := by decide +kernel

example : tableBytes (config 2) = 4096 ∧ Input.Tail.apSize (config 2) = 8192 ∧
    requestPC (config 2) = (rv_pc% KA.copyBsp [13]) ∧ blocks (config 2) = 1092 := by decide +kernel

example : wordCount (config 512) = 512 ∧ wordCount (config 513) = 512 ∧
    wordCount (config 514) = 1024 ∧
    slot (config 513) 511 + 8 = dst (config 513) 0 ∧
    slot (config 514) 512 + 4096 = dst (config 514) 0 := by decide +kernel

private theorem large : Plan (config 514) :=
  ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

example : (dst (config 514) 511).toNat + 4096 ≤ (dst (config 514) 512).toNat :=
  (large.separation (j := 511) (k := 512) (by decide) (by decide)).2.2.1

example {r : RegMap} {m : Memory} (args : Args (config 514) r)
    (mem : Before (config 514) m) :
    ∃ out, program.run (config 514).ram KA.copyBsp ⟨r,m⟩ (blocks (config 514)) =
      some (KA.frameMeta,out) ∧ AtMeta (config 514) m out :=
  toMeta large (by decide +kernel) args mem

example : ¬ room (config 0x1000000) := by decide +kernel

section
open M0.Regions.Normalize

-- The DTB is above 4 GiB. The second pool is nonempty but the AP
-- allocations must stay inside the first, even on the last iteration.
private def wide := { config 514 with ram := ⟨0x80000000,0x100000000⟩, dtbReserve := 0x200000 }

private theorem widePlan : Plan wide :=
  ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

example : Pools.highStart (layoutFor wide) = 2^32 ∧ Pools.highEnd (layoutFor wide) = wide.dtb ∧
    (cursor wide 513).limit = 2^32 ∧ (cursor wide 513).limit ≠ wide.dtb := by decide +kernel

example {r : RegMap} {m : Memory} (h : Fields wide m (dst wide 512))
    (sp : r.get 2 = callerSP) (amount : r.get 11 = 4096) (align : r.get 10 = 4096) :
    ∃ t, program.run wide.ram KA.earlyAlloc ⟨r,m⟩ 13 = some (jumpPc (r.get 1),t) ∧
      Fields wide t.mem (dst wide 513) := by
  obtain ⟨run,_,fields⟩ := allocate widePlan
    (Request.pageRequest widePlan (j := 512) (by decide)) h sp align amount
  rw [widePlan.advancePage (j := 512) (by decide)] at fields
  exact ⟨_,run,fields⟩

example {r : RegMap} {m : Memory} (args : Args wide r) (mem : Before wide m) :
    ∃ out, program.run wide.ram KA.copyBsp ⟨r,m⟩ (blocks wide) =
      some (KA.frameMeta,out) ∧ AtMeta wide m out :=
  toMeta widePlan (by decide +kernel) args mem

-- Crossing the pool boundary invalidates the low-pool request even
-- though there is enough RAM before the DTB.
example : ¬ Request wide (2^32 - 4096) 8192 := by
  intro h
  have no : ¬ ((2^32 - 4096 : PAddr).toNat + (8192 : PAddr).toNat ≤
      (Pools.lowEnd (layoutFor wide)).toNat) := by decide +kernel
  exact no h.fits

-- Each 4 KiB RAM page needs a 64-byte descriptor. Size the bank
-- so that the last descriptor ends at the exclusive low-pool limit.
-- The next AP leaves the table size unchanged but costs another page.
private def exactBank := { wide with ram := ⟨0x80000000,(2^32 - metaStart wide) * 64⟩ }
private def extraAP := { exactBank with harts := 515 }

private theorem exactPlan : Plan exactBank :=
  ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

example {r : FreeRAM}
    (v : Allocator.Cursor.Valid r (Allocator.initialFor (layoutFor exactBank)) exactBank.ram) :
    let c := cursor exactBank 513
    c.Fits c.tail (FrameMeta.bytesFor exactBank.ram) ∧
      c.tail.toNat + FrameMeta.bytesFor exactBank.ram = c.limit.toNat :=
  ⟨(exactPlan.nextMetadata (by decide +kernel) v).2.1,by decide +kernel⟩

example : metaStart exactBank + FrameMeta.bytesFor exactBank.ram = 2^32 ∧
    metaStart extraAP + FrameMeta.bytesFor extraAP.ram = 2^32 + 4096 ∧
    metaStart extraAP + FrameMeta.bytesFor extraAP.ram ≤ extraAP.dtbStart ∧
    ¬ lowRoom extraAP ∧ highRoom extraAP ∧ room extraAP :=
  by decide +kernel

end

example : Stable Rust.PostFdt.earlyPA 4 ∧ ¬ Stable Report.alloc 4 ∧
    ¬ Stable bump 8 ∧ ¬ Stable Report.storages 8 ∧ ¬ Stable current 4 := by decide +kernel

section
open M0.Runtime.Allocation.Processors

-- The three real lookup positions are disjoint from the input node.
-- A result written over that node, or into the caller's save area,
-- cannot satisfy the same layout contract.
example : Lookup.Layout 0x3c30 0x3cf0 ∧ Lookup.Layout 0x3c60 0x3ea8 ∧
    Lookup.Layout 0x3c60 0x3ec8 :=
  ⟨Lookup.localLayout, Lookup.deviceLayout, Lookup.regLayout⟩

example : ¬ Lookup.Layout 0x3c60 0x3e38 := by
  intro h
  have no : ¬ (0x3e38 + 32 ≤ Lookup.desc ∨ Lookup.desc + 112 ≤ 0x3e38) := by decide +kernel
  exact no h.separate

example : ¬ Lookup.Layout 0x3c60 0x3ed0 := by
  intro h
  have bad : ¬ (0x3ed0 + 32 ≤ 0x3ee8) := by decide
  exact bad h.fits

-- The same compiled processor loop handles any tally. Exercise the
-- transition across the pointer-table page boundary without an ELF
-- replay premise.
example {r : RegMap} {m : Memory} {st : Bytes} {pa a len : PAddr} {dt : _root_.M0.File} {j : Nat}
    (info : NodeInfo (config 514) m pa dt j) (h : Live r 513)
    (tr : Traversal (config 514) (Node.Cpus.memory st m))
    (child : Child (config 514) m st pa dt j a len) :
    ∃ k t s, program.run (config 514).ram backPC (Node.frame r st m) k =
      some (KA.fdtChild, Node.frame t s m) ∧ AtNext (config 514) 514 m t s st :=
  info.more large h tr child

-- Both the front of the iterator and the last byte are preserved.
-- The immediately following child slot may still change.
example {b : BootConfig} {i : Nat} {m : Memory} {r : RegMap} {s st : Bytes}
    (h : AtNext b i m r s st) : read s 0x3db0 8 = read st 0x3db0 8 ∧
      s 0x3df8 = st 0x3df8 ∧ s 0x3dff = st 0x3dff :=
  ⟨h.kept.word _ _ (by decide) (by decide),h.kept.flag,h.kept _ (by decide) (by decide)⟩

example : Buffer.dst = Node.Stack.addr 0x3db0 ∧
    Buffer.dst + 80 = Node.Stack.addr 0x3e00 ∧ childPA = KA.highPA (Buffer.dst + 80) :=
  by decide +kernel

-- The declared byte count includes the trailing NULs. A short file or
-- a non-ASCII byte cannot pass this reader. A nonzero suffix is part of
-- the text and must not be mistaken for a padded status.
example : Reloc.failedStatus ⟨5,[0x6c696166]⟩ 0 = true ∧
    Reloc.string ⟨5,[0x6c696166]⟩ 0 5 = true ∧
    Fdt.propertyText ⟨5,[0x6c696166]⟩ 0 5 = Fdt.ascii "fail" ∧
    Reloc.okay ⟨5,[0x6c696166]⟩ 0 = false ∧
    Reloc.string ⟨4,[0x6c696166]⟩ 0 5 = false ∧
    Reloc.string ⟨5,[0xff6c696166]⟩ 0 5 = false ∧
    Fdt.propertyText ⟨5,[0x016c696166]⟩ 0 5 ≠ Fdt.ascii "fail" ∧
    Reloc.failedStatus ⟨5,[0x79616b6f]⟩ 0 = false := by decide +kernel

-- CPU 1 is present but failed. Returning to the iterator with the
-- previous tally models the second node of a sparse four-node tree.
example {r : RegMap} {m : Memory} {st : Bytes} {pa a len : PAddr} {dt : _root_.M0.File} {j : Nat}
    (info : FailInfo (config 3) m pa dt j) (h : Live r 1)
    (tr : Traversal (config 3) (Node.Cpus.memory st m))
    (child : Child (config 3) m st pa dt j a len) :
    ∃ k t s, program.run (config 3).ram backPC (Node.frame r st m) k =
      some (KA.fdtChild, Node.frame t s m) ∧ AtNext (config 3) 1 m t s st := by
  have p : Plan (config 3) :=
    ⟨by constructor <;> decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact info.more p h tr child

-- A null child pointer at the same count takes the epilogue,
-- including all 513 AP-page copies, without a replay hypothesis.
example {r : RegMap} {m : Memory} {st : Bytes} (h : Live r 514)
    (held : Held (config 514) (Node.Cpus.memory st m)) (done : read st 0x3e00 8 = 0) :
    ∃ out, program.run (config 514).ram backPC (Node.frame r st m)
        (2 + (blocks (config 514) + 1) + 1) = some (KA.frameMeta,out) ∧
      AtMeta (config 514) (Node.Cpus.memory st m) out ∧ Metadata.Source (config 514) out.mem ∧
      Fixed (config 514) out.mem :=
  endOfChildren large (by decide +kernel) h held done

end

end Tests.M0.Allocation
