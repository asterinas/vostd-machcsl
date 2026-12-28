import M0.DeviceTree.Memory.Published

/-! Read the first RAM bank from the FDT and append it to the kernel's
region array. Keep both the row and the surrounding parser frame for
the reservation lookup that follows. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open Geometry Reloc View

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image} {n m budget search : Nat} {s t : State}

/-- Node lookup stops at the big-endian decoder. DecodeRoute.fromInput
then takes exactly 23 blocks to store the first RAM region. -/
def ramBlocks (search : Nat) := search + 23

def reservationPoint (args search : Nat) := args + 2063 + ramBlocks search

structure AtReservations (img : Image) (prefixBlocks : Nat) (t : State) : Prop where
  reached : program.run i.config.ram KA.nodeFind (i.commonStart img) prefixBlocks =
    some (KA.reservations,t)
  space : Allocation.Space i.config t.mem
  context : Parser.Context i.config t.mem
  published : Discover.Published img pa dt t.mem
  regs : Reserved.known t.regs DecodeStore.final = true
  gp : bootGP t.regs
  row : ∃ ds, View.hasSpan t.mem (Geometry.Normalize.input ds) ∧ (ramFor i.config).atOffset ds 0
  count : Report.Word t.mem Search.gapPA 8 1

section
local instance : Stack.Window := Stack.Window.deep

theorem ramFromMemoryFrame (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (atMem : i.AtMemory img n s) (cert : Discover.check img dt search = true) :
    ∃ t, program.run i.config.ram KA.fdtMemory s (ramBlocks search) = some (KA.reservations,t) ∧
      i.AtReservations img (reservationPoint n search) t ∧
      (∀ {a k x}, Report.Word s.mem a k x → Discover.Safe a k →
        DecodeRoute.Stable a k → Report.Word t.mem a k x) := by
  obtain ⟨st,has,initial⟩ := Discover.initial h ok atMem
  obtain ⟨_,ready⟩ := atMem.origin
  obtain ⟨e,base,init⟩ := environment i (j := 0) mapped (Nat.zero_le _) rfl
    (s.regs.set 1 (read st 0x6c48 8))
  have linear : e.base = Rust.linearVA pa := by rw [base,location]; simp
  have gp : bootGP e.regs := by rw [init]; exact ready.gp
  have acc := Discover.access (img := img) i (i.plan h) ok mapped hn base
  have entry := Discover.entered (m := Discover.tail img pa dt) ready.args init
  unfold Discover.check at cert
  split at cert
  case h_1 => cases cert
  rename_i pc model trace
  obtain ⟨eq,answer⟩ := Bool.and_eq_true_iff.mp cert
  rw [beq_iff_eq] at eq
  subst pc
  obtain ⟨u,small,mem,allow⟩ := run_eq acc entry.2 trace
  rw [entry.1] at small
  obtain ⟨v,left,rel,free,_⟩ := View.run initial small
  have src := Discover.source i ready has linear gp (of_decide_eq_true answer) mem allow rel
  have hi : Tail.apPA.toNat ≤ pa.toNat := by
    simp only [tailOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Nat.le_trans (Nat.le_add_right _ _) ok.2
  have ctx := Discover.context atMem.context has allow initial.2 rel.2
    (fun w safe => free (Discover.outsideTail hi safe.1) w)
    (Allocation.runShape left)
  obtain ⟨t,right,d⟩ := DecodeRoute.fromInput i (i.plan h) mapped src
  obtain ⟨_,src0,_,_,saved⟩ := atMem.parser
  have flag := saved.keep src0.flag (by decide +kernel)
  have pub : Discover.Published img pa dt v.mem :=
    Discover.published (u := u) rel.2
      (free (Discover.outsideTail hi (by decide +kernel)) flag)
  have path := Replay.Program.chain left right
  refine ⟨t,path,⟨Replay.Program.chain atMem.reached path,
    atMem.space.transport (Allocation.runShape path),Discover.decoded ctx d,
    Discover.Published.afterDecode (s := v) pub ctx.sep (Discover.above ok) d,
    d.regs,d.gp,d.row,d.count⟩,?_⟩
  intro a k x old far safe
  exact d.keep (free (Discover.outsideTail hi far.1) old) safe

theorem ramFromMemory (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (atMem : i.AtMemory img n s) (cert : Discover.check img dt search = true) :
    ∃ t, program.run i.config.ram KA.fdtMemory s (ramBlocks search) = some (KA.reservations,t) ∧
      i.AtReservations img (reservationPoint n search) t := by
  obtain ⟨t,run,post,_⟩ := ramFromMemoryFrame i h ok mapped hn atMem cert
  exact ⟨t,run,post⟩

end

theorem atReservations (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (trace : Reloc.Args.Verified img dt n) (cert : Discover.check img dt search = true) :
    ∃ t, i.AtReservations img (reservationPoint n search) t := by
  obtain ⟨_,atMem⟩ := i.atMemory h ok mapped hn trace
  obtain ⟨t,_,post⟩ := i.ramFromMemory h ok mapped hn atMem cert
  exact ⟨t,post⟩

def AfterRAM (img : Image) (n m : Nat) : Prop :=
  ∀ t, i.AtReservations img n t → Snapshot.ReachedFrom KA.reservations pa dt img i.config t m

theorem afterRamOfSearch
    (found : ∀ t, i.AtReservations img n t →
      Snapshot.searchFrom KA.reservations pa dt img i.config t budget = some m) :
    i.AfterRAM img n m := fun t initial => Snapshot.fromSearch initial.space (found t initial)

theorem afterRamOfPrefix (h : Suitable i.config allowHigh)
    (found : i.untilCpus img budget = some (n+m)) :
    i.AfterRAM img n m := by
  intro t initial
  exact (Snapshot.splitAt initial.reached).mp
    (Snapshot.search_sound (i.spaceCommon img (i.plan h).end_le) found)

theorem middleOfRAM (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (cert : Discover.check img dt search = true) (bridge : i.AfterRAM img (reservationPoint n search) m) :
    i.Middle img n (ramBlocks search+m) := by
  intro s old
  obtain ⟨t,left,post⟩ := i.ramFromMemory h ok mapped hn old cert
  unfold Snapshot.ReachedFrom
  simp only [Replay.Program.run_add,left,Option.bind_some]
  exact bridge t post

end M0.Runtime.Input
