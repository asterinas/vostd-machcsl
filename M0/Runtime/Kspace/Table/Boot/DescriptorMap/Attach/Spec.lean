import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Supply
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Spec

/-! Allocation while CursorMut::map descends. The call uses the entry
at the stack pointer and a descriptor reference in the guard array.
The parent and child locks both remain live at the return site. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear DirectMap
open Cursor.Dfs.Start (Depth)
open Report (Word)

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z c : State} {a child word : PAddr}
    {img : Image} {inv : Cached.Inventory} {l : Depth} {i : Nat}
    {g : Cursor.New.Pack.Guard} {real : BootImage}

abbrev refPtr (l : Depth) := Check.guardAt (.large l) cursorDepth + 8

abbrev tested (s : State) (child : PAddr) (l : Depth) :=
  AllocEntry.tested s callDepth child l.level 0 entrySP (refPtr l)

def fresh (inv : Cached.Inventory) := inv.pending.headD 0
def spent (inv : Cached.Inventory) := Cached.spend inv 1
def page (inv : Cached.Inventory) (i : Nat) (f : Bytes := fun _ => 0) :=
  AllocEntry.Install.updated f i (Encode.encoded (fresh inv) 0)
abbrev rows := Allocate.rows

structure Ready (img : Image) (b : BootConfig) (v : State) (a child word : PAddr)
    (l : Depth) (inv : Cached.Inventory) (i : Nat) (n : BitVec 16 := 0) : Prop where
  call : AllocEntry.Indirect b v child callDepth entrySP (refPtr l) 0 l.level
  index : PadIntegral.Read imageBank v.mem (entrySP+16) 8 (Table.Enter.ord i)
  bound : i < 512
  ra : v.regs.get 1 = Vacancy.resumePC
  gp : v.regs.get 3 = KA.cpuLocal
  held : Cursor.Lock.HeldAt b v.mem child l.level
  count : Word v.mem (Slot.pa b child 0) 2 n
  mapped : Memset.Region b.ram child 4096
  stock : Stock img b v.mem inv.pending.reverse inv.count word a
  usable : Cached.Usable b a inv
  away : child ∉ inv.pending.reverse
  enough : 1 ≤ inv.pending.length
  waiting : Waiting b v.mem a child inv

theorem Ready.ofVacancy {extra : Nat} {entries}
    (post : Vacancy.Post u v entrySP (Check.guardAt (.large l) cursorDepth) i 0)
    (call : AllocEntry.Indirect b v child callDepth entrySP (refPtr l) 0 l.level)
    (supply : Supply img b v.mem a child word g inv (extra+1) entries)
    (level : g.level.setWidth 8 = l.level)
    (gp : v.regs.get 3 = KA.cpuLocal) (bound : i < 512) :
    Ready img b v a child word l inv i entries :=
  ⟨call,post.index,bound,post.ra,gp,by rw [← level]; exact supply.held,supply.count,
    supply.mapped,supply.stock,supply.usable,supply.away,Nat.le_trans (by omega) supply.enough,supply.waiting⟩

structure Attached (img : Image) (b : BootConfig) (v z : State) (a child word : PAddr)
    (l : Depth) (inv : Cached.Inventory) (n : BitVec 16 := 0) : Prop where
  restored : AllocEntry.Restored v.regs z.regs
  tag : z.regs.get 10 = 1
  value : z.regs.get 11 = Slot.va (fresh inv) 0
  stack : z.regs.get 2 = entrySP
  gp : z.regs.get 3 = KA.cpuLocal
  ra : z.regs.get 1 = Vacancy.resumePC
  space : Walk.StackSpace z.mem
  keep : ∀ {q k val}, Word v.mem q k val → (physical entrySP).toNat + 24 ≤ q.toNat →
    q.toNat+k ≤ initStackPA.toNat + initStackSize → Word z.mem q k val
  parent : Cursor.Lock.HeldAt b z.mem child l.level
  count : Word z.mem (Slot.pa b child 0) 2 (n+1)
  held : Cursor.Lock.HeldAt b z.mem (fresh inv) (l.level-1)
  zero : Word z.mem (Slot.pa b (fresh inv) 0) 2 0
  mapped : Memset.Region b.ram (fresh inv) 4096
  stock : Stock img b z.mem (spent inv).pending.reverse (spent inv).count word a
  usable : Cached.Usable b a (spent inv)
  away : fresh inv ∉ (spent inv).pending.reverse
  parentAway : child ∉ (spent inv).pending.reverse
  debit : (spent inv).count.toNat + 4096 = inv.count.toNat
  locks : Allocate.KeepsLocks b v.mem z.mem (fresh inv)
  waiting : Waiting b z.mem a (fresh inv) (spent inv)

theorem Attached.supply {n needed} (h : Attached img b v z a child word l inv n)
    (level : g.level.setWidth 8 = l.level-1) (enough : needed ≤ (spent inv).pending.length) :
    Supply img b z.mem a (fresh inv) word g (spent inv) needed 0 :=
  ⟨by rw [level]; exact h.held,h.zero,h.mapped,h.stock,h.usable,h.away,enough,h.waiting⟩

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (real : BootImage) (img : Image) (b : BootConfig) (v : State)
    (a child word : PAddr) (l : Depth) (inv : Cached.Inventory) (i : Nat)
    (n : BitVec 16) (f : Bytes) : Binary.Contract GF where
  entry := AllocEntry.allocatePC
  exitPC := Vacancy.resumePC
  code := rows
  pre := iprop((tested v child l).own cpu ∗ block child 4096 f ∗ real.pool inv.pool.free)
  post := iprop% ∃ z : State, ⌜Attached img b v z a child word l inv n⌝ ∗ z.own cpu ∗
    block child 4096 (page inv i f) ∗ block (fresh inv) 4096 (fun _ => 0) ∗
    real.pool (spent inv).pool.free

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Attach
