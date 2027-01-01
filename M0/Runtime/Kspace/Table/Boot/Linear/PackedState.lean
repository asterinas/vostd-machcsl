import M0.Runtime.Kspace.Table.Boot.Linear.Claim
import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Client

/-! Claiming a child preserves the other cached pages, immutable data
and ISA cells. The encoded descriptor records the parent's level minus
one. Neither property depends on the depth of the current descent. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open DirectMap
open Report (Word)
open AllocEntry.Success (Packed)

set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

variable {b : BootConfig} {v z : State} {word addr q balance : PAddr}
    {img : Image} {pending : List PAddr} {l : BitVec 8}
    {m t : Memory} {k : Nat}

structure ClaimedChild (b : BootConfig) (m : Memory) (addr : PAddr) (l : BitVec 8) : Prop where
  frame : Slot.Frame b addr
  data : Word m (Slot.pa b addr 0) 4 (AllocEntry.Claimed.data l)
  locked : ∃ y : BitVec 32, y &&& 255 = 0 ∧ Word m (Table.Claim.flag b addr) 4 (y ^^^ 1)
  refs : Word m (Slot.pa b addr 5) 8 1
  method : Word m (Slot.pa b addr 6) 8 Table.Claim.method
  unlinked : Word m (Slot.pa b addr 7) 8 0

theorem ClaimedChild.keep (h : ClaimedChild b m addr l) (p : Plan b) (edit : Writes m t q k)
    (away : apart q k (Slot.pa b addr 0) 64) : ClaimedChild b t addr l := by
  have sep {loc : PAddr} {j : Nat} (low : (Slot.pa b addr 0).toNat ≤ loc.toNat)
      (high : loc.toNat + j ≤ (Slot.pa b addr 0).toNat + 64) : apart q k loc j := by
    unfold apart at away ⊢
    omega
  obtain ⟨y,free,held⟩ := h.locked
  have flag := Table.Claim.flagPos p h.frame
  have fifth := Table.Claim.position p h.frame 5
  have sixth := Table.Claim.position p h.frame 6
  have seventh := Table.Claim.position p h.frame 7
  exact ⟨h.frame,edit.keep h.data (sep (Nat.le_refl _) (by omega)),
    ⟨y,free,edit.keep held (sep (by omega) (by omega))⟩,
    edit.keep h.refs (sep (by omega) (by omega)),edit.keep h.method (sep (by omega) (by omega)),
    edit.keep h.unlinked (sep (by omega) (by omega))⟩

theorem ClaimedChild.stack (h : ClaimedChild b m addr l) (p : Plan b) (edit : Writes m t q k)
    (low : q.toNat + k ≤ initRoPA.toNat) : ClaimedChild b t addr l :=
  h.keep p edit (.inl (Nat.le_trans low (Nat.le_trans (by decide +kernel)
    (h.frame.afterDataAt p 0 (by decide)))))

theorem ClaimedChild.ofPackedAt {d : Nat} (p : Plan b) (room : AllocEntry.Room d)
    (low : 16 ≤ d) (frame : Slot.Frame b addr)
    (packed : Packed b v z addr d l) : ClaimedChild b z.mem addr l := by
  obtain ⟨w,fresh,enc⟩ := packed.trace
  obtain ⟨_,y,claim,lock,free⟩ := fresh.trace
  have flag := Table.Claim.flagPos p frame
  have fifth := Table.Claim.position p frame 5
  have sixth := Table.Claim.position p frame 6
  have seventh := Table.Claim.position p frame 7
  have held : ClaimedChild b w.mem addr l :=
    ⟨frame,lock.writes.keep claim.data (.inr (by omega)),⟨y,free,lock.held⟩,
      lock.writes.keep claim.count (.inl (by omega)),lock.writes.keep claim.table (.inl (by omega)),
      lock.writes.keep claim.unlinked (.inl (by omega))⟩
  obtain ⟨_,args,save⟩ := enc.writes
  have high := room.below
  have top := AllocEntry.Success.scratch room
  have bottom := AllocEntry.Success.encoder room low
  exact (held.stack p args (by omega)).stack p save (by omega)

theorem ClaimedChild.ofPacked (p : Plan b) (frame : Slot.Frame b addr)
    (packed : Packed b v z addr callDepth l) : ClaimedChild b z.mem addr l :=
  ofPackedAt p callRoom (by decide +kernel) frame packed

structure Stock (img : Image) (b : BootConfig) (m : Memory) (pending : List PAddr)
    (balance word : PAddr) : Prop where
  pages : Pages b m pending balance
  constants : ReadOnly img m
  isa : PTE.Encode.ISA m word

theorem Stock.stack (h : Stock img b m pending balance word) (p : Plan b) (edit : Writes m t q k)
    (low : q.toNat + k ≤ initRoPA.toNat) : Stock img b t pending balance word :=
  ⟨h.pages.stack p edit low,fun {_ _} inside => constantsAfter h.constants edit (.inl low) inside,
    h.isa.stack edit low⟩

theorem Stock.descriptor (h : Stock img b m pending balance word) (p : Plan b)
    (frame : Slot.Frame b addr) (away : addr ∉ pending)
    (edit : Writes m t q k) (lo : (Slot.pa b addr 0).toNat ≤ q.toNat)
    (hi : q.toNat + k ≤ (Slot.pa b addr 0).toNat + 64) : Stock img b t pending balance word := by
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
  exact ⟨h.pages.descriptor p frame away edit lo hi,
    fun {_ _} inside => constantsAfter h.constants edit (.inr (Nat.le_trans (by decide +kernel) high)) inside,
    h.isa.high edit high⟩

theorem Stock.packAt {d : Nat} (stock : Stock img b v.mem pending balance word) (p : Plan b)
    (room : AllocEntry.Room d) (low : 16 ≤ d) (child : Slot.Frame b addr) (away : addr ∉ pending)
    (packed : Packed b v z addr d l) : Stock img b z.mem pending balance word := by
  obtain ⟨_,step,encoded⟩ := packed.trace
  obtain ⟨_,_,claim,lock,_⟩ := step.trace
  obtain ⟨_,one,two⟩ := claim.writes
  obtain ⟨_,four,five⟩ := encoded.writes
  exact AllocEntry.Success.preserveClaim (P := fun mem => Stock img b mem pending balance word)
    p room low child one two lock.writes four five stock
    (fun old edit low => old.stack p edit low)
    (fun old edit lo hi => old.descriptor p child away edit lo hi)

theorem Stock.pack (stock : Stock img b v.mem pending balance word) (p : Plan b)
    (child : Slot.Frame b addr) (away : addr ∉ pending)
    (packed : Packed b v z addr callDepth l) : Stock img b z.mem pending balance word :=
  stock.packAt p callRoom (by decide +kernel) child away packed

/-- A successful callback preserves the remainder of the cache and
the descriptor of the claimed child across the parent's count update. -/
theorem cacheContents {d : Nat} {root arg ref pte : PAddr} {n : BitVec 16}
    {source out : State} (p : Plan b) (low : 48 ≤ d)
    (hit : Served b source v d pending addr balance l)
    (packed : Packed b v z addr d l)
    (store : AllocEntry.Install.PostAt b z out root arg ref pte n)
    (constants : ReadOnly img source.mem) (isa : PTE.Encode.ISA source.mem word)
    (parent : Slot.Frame b root) (diff : addr ≠ root)
    (absent : root ∉ pending) (spent : addr ∉ pending)
    (high : (physical (arg+8)).toNat + 8 ≤ initRoPA.toNat) :
    ClaimedChild b out.mem addr l ∧ Stock img b out.mem pending (balance-4096) word := by
  have initial : Stock img b v.mem pending (balance-4096) word :=
    ⟨hit.rest,hit.ro low constants,hit.isa low isa⟩
  have room := hit.input.room
  have frame := hit.input.frame
  have bank := initial.packAt p room (by omega) frame spent packed
  have child := ClaimedChild.ofPackedAt p room (by omega) frame packed
  obtain ⟨_,copy,inc⟩ := store.writes
  refine ⟨(child.stack p copy high).keep p inc ?_,
    (bank.stack p copy high).descriptor p parent absent inc (Nat.le_refl _) (by omega)⟩
  have gap := AllocEntry.Success.slotsApart p frame parent (Ne.symm diff)
  unfold apart at gap ⊢
  omega

end M0.Runtime.Kspace.Table.Boot.Linear
