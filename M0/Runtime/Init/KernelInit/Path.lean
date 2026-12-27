import M0.Runtime.Init.KernelInit.Frames

/-! Three consecutive non-leaf calls. All stack writes are retained
in the postcondition, including the three link registers. -/
namespace M0.KernelInit
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

open M0.Mapped.Prologue

def push (r : RegMap) (pc d : Addr) := (r.set 1 (pc+8)).set 2 d
def store {n : Nat} (f : Frame n) (r : RegMap) (pc d : Addr) :=
  f.saved (r.set 1 (pc+8)) d

def firstRegs (l : Layout) (r : RegMap) := push r l.caller l.first
def secondRegs (l : Layout) (r : RegMap) := push (firstRegs l r) (l.startKernel+4) l.second
def thirdRegs (l : Layout) (r : RegMap) := push (secondRegs l r) (l.ostdInit+10) l.third

def store1 (l : Layout) (r : RegMap) := store startFrame r l.caller l.first
def store2 (l : Layout) (r : RegMap) := store initFrame (firstRegs l r) (l.startKernel+4) l.second
def store3 (l : Layout) (r : RegMap) := store extFrame (secondRegs l r) (l.ostdInit+10) l.third

def firstRows (l : Layout) := Call.rows bootCall l.caller ++ startFrame.rows l.startKernel
def secondRows (l : Layout) := Call.rows startCall (l.startKernel+4) ++ initFrame.rows l.ostdInit
def thirdRows (l : Layout) := Call.rows initCall (l.ostdInit+10) ++ extFrame.rows l.extensionInit

def rows (l : Layout) := firstRows l ++ (secondRows l ++ thirdRows l)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

def stack (l : Layout) (x y z : Bytes) : IProp GF := iprop%
  block (phys l.first) 0x10 x ∗ block (phys l.second) 0x20 y ∗ block (phys l.third) 0x2e0 z

include hc

theorem pushFrame {n : Nat} {p : Call.Pair} {pc dest : Addr} {f : Frame n}
    (r : RegMap) (d : Addr) (xs : Bytes) (hv : Call.Valid p) (hp : Call.Placed p pc dest)
    (hd : Copy.Range d n) (hs : r.get 2 = d + BitVec.ofNat 64 n)
    (hf : readable (f.rows dest) = true) :
    path (GF := GF) cpu c pc iprop(gprFile cpu r ∗ block (phys d) n xs)
      (Call.rows p pc ++ f.rows dest) (f.exitPC dest)
      iprop(gprFile cpu (push r pc d) ∗ block (phys d) n (store f r pc d xs)) :=
  ((Call.invoke cpu hc r hv hp).frame _).append
    (enter cpu hc f (r.set 1 (pc+8)) d dest xs hd hs hf)

theorem enterAt {l : Layout} (loc : Placement l) (r : RegMap)
    (hs : r.get 2 = l.kernel.highStack - 0x80) (x y z : Bytes) :
    path (GF := GF) cpu c l.caller iprop(gprFile cpu r ∗ stack l x y z)
      (rows l) (l.extensionInit + 0x38)
      iprop(gprFile cpu (thirdRegs l r) ∗ stack l (store1 l r x) (store2 l r y) (store3 l r z)) := by
  have h1 := pushFrame cpu hc (f := startFrame) r l.first x bootCall_valid loc.boot
    loc.firstStack (by rw [hs, Layout.first, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl) loc.first
  have h2 := pushFrame cpu hc (f := initFrame) (firstRegs l r) l.second y startCall_valid loc.start
    loc.secondStack (by
      change l.first = _
      rw [Layout.first, Layout.second, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl) loc.second
  have h3 := pushFrame cpu hc (f := extFrame) (secondRegs l r) l.third z initCall_valid loc.init
    loc.thirdStack (by
      change l.second = _
      rw [Layout.second, Layout.third, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl) loc.third
  rw [loc.firstEnd] at h1
  rw [loc.secondEnd] at h2
  rw [loc.thirdEnd] at h3
  let fx := block (GF := GF) (phys l.first) 0x10 (store1 l r x)
  let fy := block (GF := GF) (phys l.second) 0x20 (store2 l r y)
  let y0 := block (GF := GF) (phys l.second) 0x20 y
  let z0 := block (GF := GF) (phys l.third) 0x2e0 z
  let yFrame := iprop(y0 ∗ z0)
  let zFrame := iprop(z0 ∗ fx)
  let top := iprop(fx ∗ fy)
  have step2 := (h2.frame zFrame).consequence
    (A := iprop((gprFile cpu (firstRegs l r) ∗ fx) ∗ yFrame))
    (B := iprop((gprFile cpu (secondRegs l r) ∗ z0) ∗ top))
    (by unfold yFrame zFrame y0; iintro ⟨⟨Hr,Hx⟩,Hy,Hz⟩; iframe Hr Hy Hz Hx)
    (by unfold zFrame top fy secondRegs store2; iintro ⟨⟨Hr,Hy⟩,Hz,Hx⟩; iframe Hr Hz Hx Hy)
  refine ((h1.frame yFrame).append (step2.append (h3.frame top))).consequence ?_ ?_
  · unfold stack yFrame y0 z0
    iintro ⟨Hr,Hx,Hy,Hz⟩; iframe Hr Hx Hy Hz
  · unfold stack top fx fy thirdRegs store3
    iintro ⟨⟨Hr,Hz⟩,Hx,Hy⟩; iframe Hr Hx Hy Hz

end M0.KernelInit
