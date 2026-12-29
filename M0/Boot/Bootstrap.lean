import M0.Layout.PcRel
import M0.Boot.Entry
import MachCSL.Superpage

/-! Single-hart bootstrap. All writes in this prefix are aligned doublewords.
Use the values actually supplied by Sail when servicing subsequent reads. -/

namespace M0
open MachCSL MachCSL.ArchSem LeanRV64D

abbrev Stores := List (BitVec 64 × BitVec 64)

/-- Compute both walks from the layout, including the Sv39 fallback.
The concrete prefix proves these exact stores for its decoded program. -/
def KernelLayout.stores (l : KernelLayout) : Stores :=
  let ppn (a : BitVec 64) := a.extractLsb' 12 44
  let idx (level : Nat) := vpnIdx (PagingMode.sv48.vpnOf l.kernelBase) level
  [(l.phys l.loadedOffset, l.offset),
   (pteAddr (ppn l.bootL2) (idx 1), mkPte (ppn l.physBase) 0xcf),
   (pteAddr (ppn l.fallbackL3) (idx 2), kPtr (ppn l.bootL2)),
   (pteAddr (ppn l.bootL3) (idx 2), kPtr (ppn l.bootL2)),
   (pteAddr (ppn l.rootPageTable) (idx 3), kPtr (ppn l.bootL3))]

def bootStores : Stores := KA.linked.stores

def Image.pte (img : Image) (stores : Stores) (p : BitVec 64) : BitVec 64 :=
  match stores.lookup p with
  | some v => v
  | none => BitVec.ofNat 64 (readLE (fun n => (img.boot.byte n).toNat) p.toNat 8)

structure BootTrace where
  stores : Stores := []
  reads : List (BitVec 64) := []
  prevFetch : BitVec 64 × Nat := (0, 0)
  lastFetch : BitVec 64 × Nat := (0, 0)

private def runBoot (img : Image) : Nat → BootTrace → Trace → Option (BootTrace × RegFile)
  | 0, _, _ => none
  | _+1, t, .pure (_, f) => some (t, f)
  | n+1, t, .impure (.inl (.ok (.memRead q))) k => do
    guard (q.numTag == 0)
    let p := q.address.toNat
    if akIfetch q.accessKind then
      guard (q.size == 2 || q.size == 4)
      guard (img.segments.any fun s => (s.flags &&& 1) == 1 &&
        s.pa ≤ p && p + q.size ≤ s.pa + s.filesz)
      guard (t.stores.all fun (a, _) => p + q.size ≤ a.toNat || a.toNat + 8 ≤ p)
      let w := readLE (fun j => (img.boot.byte j).toNat) p q.size
      runBoot img n {t with prevFetch := t.lastFetch, lastFetch := (q.address, q.size)}
        (k (.ok (BitVec.ofNat (8 * q.size) w, 0)))
    else
      guard (LeanRV64D.ak_is_ttw q.accessKind && q.size == 8 && p % 8 == 0)
      guard (img.segments.any fun s => (s.flags &&& 4) == 4 && s.pa ≤ p && p + 8 ≤ s.pa + s.memsz)
      let v := img.pte t.stores q.address
      runBoot img n {t with reads := q.address :: t.reads}
        (k (.ok (BitVec.ofNat (8 * q.size) v.toNat, 0)))
  | n+1, t, .impure (.inl (.ok (.memWrite q w _))) k => do
    let p := q.address.toNat
    guard (q.numTag == 0 && akPlain q.accessKind && q.size == 8 && p % 8 == 0)
    guard (img.segments.any fun s => (s.flags &&& 2) == 2 && s.pa ≤ p && p + 8 ≤ s.pa + s.memsz)
    runBoot img n {t with stores := (q.address, BitVec.ofNat 64 w.toNat) :: t.stores} (k (.ok ()))
  | _+1, _, _ => none

/-- The concrete state immediately before the first high-half fetch. -/
noncomputable def Image.afterJump (img : Image) : Option (BootTrace × RegFile) :=
  runBoot img 160 {} (start img 67)

def highPC : BitVec 64 := KA.bsp_boot_virt

/-- Both prepared roots must cover the identity fetch after the SATP
write and the first virtual instruction. Only Sv48 runs on this hart. -/
def Image.mappingsOK (img : Image) : Bool :=
  let read := img.pte bootStores.reverse
  let check (m : PagingMode) (root : BitVec 44) (va pa : BitVec 64)
      (level : Nat) (addr : BitVec 64) :=
    match m.resolvePage read root va with
    | some l => l.level == level && l.addr == addr && l.physical va == pa &&
        (l.pte &&& 0xff#64) == 0xcf
    | none => false
  let lo := (rv_pc% KA._start [59])
  check .sv48 KA.rootPPN lo lo 3 (pteAddr KA.rootPPN 0) &&
  check .sv39 KA.fallbackPPN lo lo 2 (pteAddr KA.fallbackPPN 2) &&
  check .sv48 KA.rootPPN highPC (KA.highPA KA.bsp_boot_virt) 1 (pteAddr KA.l2PPN 1) &&
  check .sv39 KA.fallbackPPN highPC (KA.highPA KA.bsp_boot_virt) 1 (pteAddr KA.l2PPN 1)

/-- Inspect both surviving TLB entries after the second SFENCE.VMA. -/
private def cached (img : Image) (t : BootTrace) (f : RegFile) (va : BitVec 64) : Bool :=
  let m := PagingMode.sv48
  let vpn := m.vpnOf va
  match m.resolvePage (img.pte t.stores) KA.rootPPN va, (f .tlb)[tlbHash vpn]'(tlbHash_lt vpn) with
  | some l, some e =>
    let ppn := pagePpn l.level (ptePpn l.pte) vpn
    let expected := pageEntry l.level vpn ppn l.pte l.addr
    e == expected &&
    Functions.match_TLB_Entry e 0 0 (BitVec.signExtend 47 vpn) .S_Stage &&
    Functions.tlb_get_ppn m.width e vpn == ppn
  | _, _ => false

/-- The state just after the high-half AUIPC, exposed for comparison
with the register map returned by the Iris proof. -/
noncomputable def Image.afterSwitch (img : Image) : Option (BootTrace × RegFile) :=
  runBoot img 160 {} (start img 68)

/-- With Ziccif, a word-aligned AUIPC uses one fetch. At the other
halfword alignment the two fetches cover consecutive halves of the word.
The preceding aligned C.JR is fetched as a full word in this boot image. -/
def BootTrace.highFetch (t : BootTrace) (jump entry : BitVec 64) : Bool :=
  let pa := KA.highPA entry
  if entry.toNat % 4 == 0 then
    t.prevFetch == (jump, 4) && t.lastFetch == (pa, 4)
  else
    entry.toNat % 4 == 2 && t.prevFetch == (pa, 2) && t.lastFetch == (pa + 2, 2)

/-- Retire the first high-half AUIPC using its actual fetch granularity.
The five TTW reads comprise the identity walk before and after SFENCE.VMA
and the three-level high-half walk. No other data accesses are accepted. -/
noncomputable def Image.switchOK (img : Image) : Bool :=
  match img.afterSwitch with
  | none => false
  | some (t, f) =>
    t.stores.reverse == bootStores &&
    t.reads.reverse == [pteAddr KA.rootPPN 0, pteAddr KA.rootPPN 0,
      pteAddr KA.rootPPN 511, pteAddr KA.l3PPN 510, pteAddr KA.l2PPN 1] &&
    t.highFetch (rv_pc% KA._start [76]) highPC &&
    cached img t f (rv_pc% KA._start [72]) && cached img t f highPC &&
    f .cur_privilege == Privilege.Supervisor && f .satp == PagingMode.sv48.satp KA.rootPPN &&
    f .PC == highPC + 4 && f .x5 == PcRel.upper highPC KA.bssStart && f .x2 == KA.sp &&
    f .x10 == 0#64 && f .x11 == dtb

end M0
