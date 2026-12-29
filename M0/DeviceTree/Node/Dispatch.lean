import M0.DeviceTree.Node.Reader

/-! Dispatch inside find_node's property loop. A property enters its
decoder. An opening or closing tag takes the non-property path. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def dispatchPc (t : Nat) := if t = 3 then (rv_pc% KA.nodeFind [322]) else (rv_pc% KA.nodeFind [330])

def dispatched (r : RegMap) (v : PAddr) (t : Nat) :=
  let r := (r.set 10 v).set 11 0
  let r := ((r.set 12 0).set 13 (BitVec.ofNat 64 t)).set 10 0
  let r := ((r.set 11 0).set 12 0).set 13 (reversed t)
  ((r.set 10 0).set 12 (reversed t)).set 10 (reversed t)

theorem classify (c : Context) {r : RegMap} {st : Bytes} {m : Memory} {v : PAddr}
    (slice : r.get 9 = KA.sp - 0x31b0) (prop : r.get 20 = 0x3000000)
    (ptr : read st 0xe50 8 = v) {t : Nat} (tag : Tag c.bank st m v t)
    (tok : t = 1 ∨ t = 2 ∨ t = 3) :
    program.run c.bank propLoop (frame r st m) 1 =
      some (dispatchPc t, frame (dispatched r v t) st m) := by
  let u := r.set 20 0x3000000
  have h : u = r := set_known _ _ _ prop
  have addr : effective u 9 0 = KA.sp - 0x31b0 := by
    rw [h, effective, slice]
    decide +kernel
  rw [← h, one Blocks.nodeFind_at310]
  simp only [sites, Blocks.nodeFind_at310, basic, Option.getD_some]
  rw [stackLoad c .ld 10 9 0 (KA.sp - 0x31b0) (rv_pc% KA.nodeFind [311]) 0xe50 addr]
  simp only [Load.extend, Load.width, ptr]
  rw [byteLoad false 11 10 1 (rv_pc% KA.nodeFind [312]) tag.b1,
      byteLoad false 12 10 2 (rv_pc% KA.nodeFind [313]) tag.b2,
      byteLoad true 13 10 3 (rv_pc% KA.nodeFind [314]) tag.lo,
      byteLoad false 10 10 0 (rv_pc% KA.nodeFind [315]) tag.hi]
  dsimp only [u]
  rcases tok with rfl | rfl | rfl <;> rfl

def rootTag (dt : File) := Fdt.word dt (Fdt.word dt 8 + 8)

def classified (r : RegMap) (p n : PAddr) (t : Nat) :=
  dispatched (beforeProperty r p n t) (p+8) t

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem classifyRoot (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (hp : NoRootNop dt) (f : RegFile) :
    ∃ r st m,
      let p := Find.ptr pa dt
      let n := Find.length pa dt
      let t := rootTag dt
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) 65 =
        some (dispatchPc t, frame (classified r p n t) st (blob pa dt :: m)) ∧
      Cursor r p n ∧ View st p n ∧ (t = 1 ∨ t = 2 ∨ t = 3) ∧ Published pa dt m := by
  obtain ⟨r, st, m, h, cur, v, _, pub⟩ := scanRoot i k ok key mapped hn f
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  obtain ⟨tag, tok⟩ := firstTag i (bounds i ok).2 mapped hn hp st m
  have fit : 12 ≤ (Find.length pa dt).toNat := by rw [Find.length_eq]; exact (firstChild i hn).space
  have a := readTag c cur v fit tag tok
  have b := classify c (r := beforeProperty r (Find.ptr pa dt) (Find.length pa dt) (rootTag dt))
    cur.slice rfl v.slice tag tok
  exact ⟨r, st, m, Program.chain (Program.chain h a) b, cur, v, tok, pub.descriptor⟩

theorem rootDispatch (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : NoRootNop dt) :
    ∃ r st m,
      let p := Find.ptr pa dt
      let n := Find.length pa dt
      let t := rootTag dt
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) 65 =
        some (dispatchPc t, frame (classified r p n t) st (blob pa dt :: m)) ∧
      Cursor r p n ∧ View st p n ∧ (t = 1 ∨ t = 2 ∨ t = 3) ∧ Published pa dt m :=
  classifyRoot i k (i.tailFits linked.tailLayout fits space) linked.key mapped hn hp (i.handoffFile k)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootDispatch (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (hp : NoRootNop dt) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img (dispatchPc (rootTag dt)) 65) := by
  obtain ⟨_, _, _, h, _⟩ := rootDispatch i k linked fits space mapped hn hp
  exact i.bootSegment k a args linked fits space h

end M0.Runtime.Node
