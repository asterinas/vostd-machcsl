import M0.DeviceTree.CPU.Preserve
import M0.DeviceTree.CPU.Count
import M0.Runtime.Processors.Initial

/-! One step of count_processors, including the iterator call. The
plan supplies file offsets and block counts, never concrete pointers or
registers. It can include failed CPUs and short non-CPU names at any position. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Child
open Allocation Allocation.Processors Node.Cpus

inductive Kind where
  | cpu (enabled : Bool)
  | topology

def Kind.delta : Kind → Nat
  | .cpu ok => ok.toNat
  | .topology => 0

structure Item where
  step : Step
  kind : Kind

def Kind.matchesFile (img : Image) (dt : File) (_first : Bool) (s : Step) : Kind → Bool
  | .cpu ok => countable img dt s ok
  | .topology => (Fdt.cstr dt (s.name dt) (s.length+1)).any fun name =>
      decide (name.length = s.length ∧ CpuMap.Skippable name)

def Item.valid (img : Image) (dt : File) (first : Bool) (parent pos : Nat) (x : Item) :=
  x.step.parent == parent && x.step.pos == pos && check img dt (counting first) x.step &&
    x.kind.matchesFile img dt first x.step

def Before (first : Bool) (b : BootConfig) (n : Nat) (r : RegMap) (m : Memory) :=
  if first then n = 0 ∧ bootGP r ∧ Held b m else Live r n ∧ Traversal b m

structure At (first : Bool) (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File)
    (n parent pos : Nat) (r : RegMap) (st : Bytes) : Prop where
  call : Call (counting first) r
  cursor : Cursor st pa dt 0x3db0 parent pos
  before : Before first b n r (memory st m)

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory} {first : Bool} {s : Step}
  {r t : RegMap} {st u : Bytes} {b : BootConfig} {n parent pos : Nat}

theorem Result.before (res : Result (counting first) s pa dt r t st u)
    (h : Before first b n r (memory st m)) : Before first b n t (memory u m) := by
  unfold Before at *
  cases first <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
  · exact ⟨res.live h.1,res.traversal h.2⟩
  · exact ⟨h.1,res.returned.gp.trans h.2.1,res.held h.2.2⟩

theorem advance (cur : Cursor st pa dt 0x3db0 parent pos) (h : AtNext b n m t u st) :
    At false b m pa dt n parent pos t u :=
  ⟨⟨h.ra,h.live.stack,h.dst,h.ptr⟩,cur.keep h.kept,h.live,h.held⟩

theorem runItem (f : Files i img m) (p : Plan i.config allowHigh) {x : Item}
    (atCall : At first i.config (Node.blob pa dt :: m) pa dt n parent pos r st)
    (h : x.valid img dt first parent pos = true) :
    ∃ k v w, program.run i.config.ram KA.fdtChild (Stack.frame r st (Node.blob pa dt :: m)) k =
      some (KA.fdtChild,Stack.frame v w (Node.blob pa dt :: m)) ∧
      At false i.config (Node.blob pa dt :: m) pa dt (n+x.kind.delta) parent x.step.stop v w := by
  rcases x with ⟨step,kind⟩
  simp only [Item.valid,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,exec⟩,yes⟩ := h
  obtain ⟨t,u,left,res⟩ := runChild i f.inside f.above f.mapped f.published f.reader
    atCall.call atCall.cursor exec
  have pre := res.before atCall.before
  have cur := res.cursor atCall.cursor
  have sp' : t.get 2 = Processors.sp := (res.returned.sp.trans atCall.call.sp).trans
    (show Stack.addr 0x3d20 = Processors.sp by decide +kernel)
  cases kind with
  | cpu ok =>
    obtain ⟨_,v,w,right,done⟩ := f.countChild p first ok n step res sp' pre yes
    exact ⟨_,v,w,transfer left right,advance cur done⟩
  | topology =>
    obtain ⟨name,parsed,ok⟩ := (Option.any_eq_true _ _).mp yes
    obtain ⟨len,short⟩ := of_decide_eq_true ok
    have ret : CpuMap.Returned u (Node.Name.location pa (step.name dt)) name.length := by
      rw [len]
      exact ⟨res.name,res.length⟩
    cases first with
    | false =>
      change Live t n ∧ Traversal _ _ at pre
      obtain ⟨q,right,post⟩ := CpuMap.fromName p pre.1 f.reader parsed short ret
      exact ⟨_,q,u,transfer left right,advance cur
        ⟨post.live,post.link,post.out,post.it,pre.2,Processors.Iterator.Kept.refl _⟩⟩
    | true =>
      change n = 0 ∧ bootGP t ∧ Held _ _ at pre
      obtain ⟨rfl,gp,held⟩ := pre
      obtain ⟨_,q,w,right,done⟩ := CpuMap.initial p sp' gp held f.reader parsed short ret
      exact ⟨_,q,w,transfer left right,advance cur done⟩

end Child

end M0.Runtime.Reloc
