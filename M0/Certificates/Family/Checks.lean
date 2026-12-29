import M0.Certificates.Family.Payloads
import M0.Certificates.Certificate

/-! Check symbolic execution once for all DTBs that vary only in the
RAM tuple and guarded fields. Only the ISA loop reads CPU status. -/

namespace M0.Runtime.Reloc.Family
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

/-- A reusable trace must agree on both the field location and the two
cell counts. Equal total length alone cannot distinguish 1+2 from 2+1. -/
def bankSignature (dt : File) := (Geometry.DecodeRoute.offset dt,Fdt.memoryWidths dt)

def bank (dt : File) : Hole :=
  ⟨(Geometry.DecodeRoute.offset dt).getD 0,(Fdt.memoryWidths dt).length⟩

private def payload (node : Fdt.Node) (key : String) : List Hole :=
  ((node.get key).map fun p => Hole.mk p.off p.len).toList

/-- The kernel stores hart IDs in u32 values. In a two-cell reg
property only the low word is editable. The upper word remains part of
the checked source, even for a CPU that is currently disabled. -/
def regSlot (p : Fdt.Field) : Hole :=
  if p.len = 8 then ⟨p.off + 4,4⟩ else ⟨p.off,p.len⟩

def regSlots (node : Fdt.Node) := ((node.get "reg").map regSlot).toList

def cpuFields (dt : File) (status : Bool) : List Hole :=
  match Fdt.parse dt with
  | none => []
  | some t =>
    payload t.cpus "timebase-frequency" ++ t.children.flatMap fun node =>
      if node.named "cpu" then
        regSlots node ++ if status then payload node "status" else []
      else []

def editableFields (dt : File) (status : Bool) : List Hole :=
  cpuFields dt status ++ Payloads.fields dt

def scanMask (dt : File) : Mask := ⟨bank dt,editableFields dt true⟩
def probeMask (dt : File) : Mask := ⟨bank dt,editableFields dt false⟩

section
variable [Stack.Window]

def checked (h : Mask) (d : Data) (post : Cut → Prop) (c : Cut) : List (Nat × Cut) → Prop
  | [] => advance h d c 0 = some c ∧ post c
  | (n,q)::rest => advance h d c n = some q ∧ checked h d post q rest

theorem push {h : Mask} {d : Data} {post : Cut → Prop} {c q : Cut} {n : Nat}
    {xs : List (Nat × Cut)} (eq : advance h d c n = some q) (tail : checked h d post q xs) :
    checked h d post c ((n,q)::xs) := ⟨eq,tail⟩

def Trace (h : Mask) (d : Data) (post : Cut → Prop) (c : Cut) (n : Nat) :=
  ∃ xs, (xs.map Prod.fst).sum = n ∧ checked h d post c xs

end

section
local instance : Stack.Window := Stack.Window.deep

def discover (img : Image) (dt : File) (steps : Nat) : Bool :=
  match run (scanMask dt) (Discover.data img dt) KA.fdtMemory Discover.start steps with
  | none => false
  | some (pc,t) => pc == Geometry.DecodeStart.pc && decide (Discover.Answer dt t)

def reservations (img : Image) (dt : File) (n k : Nat) : Prop :=
  (Reserve.off dt).toNat < dt.size ∧
  Trace (scanMask dt) (Discover.data img dt) (fun t => Reserve.empty t = true) (Reserve.start dt) n ∧
  Trace (scanMask dt) (Reserve.initData img dt) (fun t => Reserve.noInitrd t = true) Reserve.initStart k

end

open Allocation Allocation.Processors Node.Cpus

def enter (img : Image) (dt : File) (route : Child.Route) : Bool :=
  match run (scanMask dt) (Enter.data dt (roBytes img)) KA.cpus Enter.initial route.lookupBlocks with
  | none => false
  | some (pc,t) => pc == Buffer.startPC &&
      decide (Enter.Answer dt route.children.parent route.children.start t)

def child (img : Image) (dt : File) (f : Child.Frame) (s : Child.Step) : Bool :=
  match run (scanMask dt) (raw dt (roBytes img) (Child.writable f)) KA.fdtChild
      (Child.start f s dt) s.blocks with
  | none => false
  | some (pc,t) => pc == f.ret && decide (Child.Answer f s dt t)

def walk (img : Image) (dt : File) : List Child.Item → Bool → Bool
  | [], _ => true
  | x :: xs, first => child img dt (Child.counting first) x.step && walk img dt xs false

/-- The CPU names, properties and schedule are file checks, independent
of the execution traces. -/
def items (img : Image) (dt : File) (parent expected : Nat) :
    List Child.Item → Bool → Nat → Nat → Bool
  | [], first, pos, n =>
    !first && n == expected && Runtime.Iterator.endCheck dt pos
  | x :: xs, first, pos, n =>
    (x.step.parent == parent && x.step.pos == pos && x.kind.matchesFile img dt first x.step) &&
      items img dt parent expected xs false x.step.stop (n+x.kind.delta)

def metadata (img : Image) (dt : File) (q : Child.Schedule) (n : Nat) : Bool :=
  items img dt q.parent n q.items true q.start 0

/-- The DTB descriptor and length are also read outside the instruction
guard. Compare them explicitly even for masks supplied by a client. -/
structure Agreement (h : Mask) (src dt : File) : Prop where
  size : dt.size = src.size
  header : ∀ j < 40, dt.byte j = src.byte j
  bytes : ∀ j < src.size, h.outside j 1 → dt.byte j = src.byte j

/-- Transport the extension check with the same descriptor and masked
byte agreement as an ordinary trace. A checked loop with invariant
branches can discharge this obligation without replaying the full scan. -/
def FeatureProof (img : Image) (src : File) (n : Nat) (masks : Feature.Masks := .reference) : Prop :=
  ∀ {dt : File}, Agreement (probeMask src) src dt → Feature.Verified img dt n masks

structure Certificate (img : Image) (src : File) (harts : Nat)
    (masks : Feature.Masks := .reference) where
  args : Nat
  memoryBlocks : Nat
  reserved : Nat
  initrd : Nat
  features : Nat
  route : Child.Route
  chosen : @Trace Stack.Window.whole (scanMask src) (Args.data img src) Args.Final (Args.start src) args
  ram : discover img src memoryBlocks = true
  tables : reservations img src reserved initrd
  globals : Globals.imageOK img = true
  probe : FeatureProof img src features masks
  cpus : enter img src route = true
  children : walk img src route.children.items true = true
  cpuFile : metadata img src route.children harts = true

end M0.Runtime.Reloc.Family
