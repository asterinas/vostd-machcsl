import M0.DeviceTree.Node.RootGroup

/-! Recheck the cursor's length and tag after the property loop.
When it points to a child node, the binary calls find_node recursively
on the unconsumed suffix and the same mutable cursor. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

variable {r : RegMap} {st : Bytes} {m : Memory} {q : Query} {j : Nat}
    {dt : File} {pa : PAddr}

def constants (r : RegMap) := (r.set 20 4).set 21 0x1000000

def checked (r : RegMap) (v n : PAddr) :=
  let r := (((constants r).set 10 n).set 11 v).set 12 0
  let r := ((r.set 13 0).set 14 1).set 15 0
  let r := ((r.set 12 0).set 13 0).set 14 0x1000000
  ((r.set 12 0).set 13 0x1000000).set 13 0x1000000

theorem checkChild (c : Context) (reader : Reader c.bank m pa dt) (live : Live r q)
    (s : Slice st 0xe50 pa dt j) (room : j+4 ≤ Fdt.word dt 36) (tag : token dt j = 1) :
    program.run c.bank (rv_pc% KA.nodeFind [330]) (frame r st m) 3 =
      some ((rv_pc% KA.nodeFind [346]), frame (checked r (address pa dt j) (available dt j)) st m) := by
  have init : program.run c.bank (rv_pc% KA.nodeFind [330]) (frame r st m) 1 =
      some ((rv_pc% KA.nodeFind [332]), frame (constants r) st m) := by
    rw [one Blocks.nodeFind_at330]
    rfl
  let z := (constants r).set 10 (available dt j)
  have ptr : program.run c.bank (rv_pc% KA.nodeFind [332]) (frame (constants r) st m) 1 =
      some ((rv_pc% KA.nodeFind [334]), frame z st m) := by
    have cond : bcond .BLTU (z.get 10) (z.get 20) = false := by
      change bcond .BLTU (available dt j) 4 = false
      simp only [bcond, BitVec.ult, decide_eq_false_iff_not, available_eq reader]
      change ¬ (Fdt.word dt 36 - j) < 4
      omega
    rw [one Blocks.nodeFind_at332]
    simp only [sites, Blocks.nodeFind_at332, basic, Option.getD_some]
    erw [loadSlot c.window 9 10 0xe50 8 (rv_pc% KA.nodeFind [333]) (available dt j)
          (by exact live.slice) (by decide) (by decide +kernel) s.len,
        branch .BLTU 10 20 (-0x106) false (rv_pc% KA.nodeFind [334]) cond]
    rfl
  have v := reader.tag room tag (by decide) st
  refine Program.chain (n := 1) (Program.chain init ptr) ?_
  rw [one Blocks.nodeFind_at334]
  simp only [sites, Blocks.nodeFind_at334, basic, Option.getD_some]
  erw [loadSlot c.window 9 11 0xe50 0 (rv_pc% KA.nodeFind [335]) (address pa dt j)
        (by exact live.slice) (by decide) (by decide +kernel) s.ptr,
      byteLoad false 12 11 1 (rv_pc% KA.nodeFind [336]) v.b1,
      byteLoad false 13 11 2 (rv_pc% KA.nodeFind [337]) v.b2,
      byteLoad true 14 11 3 (rv_pc% KA.nodeFind [338]) v.lo,
      byteLoad false 15 11 0 (rv_pc% KA.nodeFind [339]) v.hi]
  rfl

def recurse (r : RegMap) :=
  let r := (r.set 10 (r.get 8)).set 11 (r.get 9)
  let r := (r.set 12 (r.get 22)).set 13 (r.get 24)
  let r := ((r.set 14 (r.get 18)).set 15 (r.get 19)).set 16 (r.get 26)
  (r.set 1 (rv_pc% KA.nodeFind [353])).set 1 (rv_pc% KA.nodeFind [355])

theorem jump (bank : RamBank) (r : RegMap) (st : Bytes) (m : Memory) :
    program.run bank (rv_pc% KA.nodeFind [346]) (frame r st m) 1 =
      some (KA.nodeFind, frame (recurse r) st m) := by
  have mv (v : PAddr) : applyWord (· + ·) 0 v = v := by simp [applyWord_eq]
  rw [one Blocks.nodeFind_at346]
  simp only [sites, Blocks.nodeFind_at346, basic, Option.getD_some]
  rw [core (rv_pc% KA.nodeFind [347]) 10 (applyWord (· + ·) 0 (r.get 8)), mv,
      core (rv_pc% KA.nodeFind [348]) 11 (applyWord (· + ·) 0 (r.get 9)), mv,
      core (rv_pc% KA.nodeFind [349]) 12 (applyWord (· + ·) 0 (r.get 22)), mv,
      core (rv_pc% KA.nodeFind [350]) 13 (applyWord (· + ·) 0 (r.get 24)), mv,
      core (rv_pc% KA.nodeFind [351]) 14 (applyWord (· + ·) 0 (r.get 18)), mv,
      core (rv_pc% KA.nodeFind [352]) 15 (applyWord (· + ·) 0 (r.get 19)), mv,
      core (rv_pc% KA.nodeFind [353]) 16 (applyWord (· + ·) 0 (r.get 26)), mv]
  rfl

structure Recursive (r : RegMap) (q : Query) : Prop where
  link : r.get 1 = (rv_pc% KA.nodeFind [355])
  sp : r.get 2 = KA.sp - 0x3340
  buf : r.get 10 = q.out
  cursor : r.get 11 = KA.sp - 0x31b0
  key : r.get 12 = q.key
  len : r.get 13 = q.count
  tree : r.get 14 = KA.deviceTree
  parent : r.get 15 = q.parent
  extent : r.get 16 = q.extent

theorem descend (c : Context) (reader : Reader c.bank m pa dt) (live : Live r q)
    (s : Slice st 0xe50 pa dt j) (room : j+4 ≤ Fdt.word dt 36) (tag : token dt j = 1) :
    ∃ t, program.run c.bank (rv_pc% KA.nodeFind [330]) (frame r st m) 4 =
      some (KA.nodeFind, frame t st m) ∧ Recursive t q := by
  have a := checkChild c reader live s room tag
  have b := jump c.bank (checked r (address pa dt j) (available dt j)) st m
  exact ⟨_,Program.chain a b,rfl,live.sp,live.out,live.slice,live.key,live.count,live.tree,
    live.parent,live.extent⟩

variable [platform : Board] {fw : Nat} (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {img : Image}

theorem descendWith (ok : i.tailOK img = true) (path : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (child : HasChild dt) (f : RegFile)
    (text : ∀ m, PublishedFrom pa dt m img → Texts i.config.ram (blob pa dt :: m) pa dt 8) :
    ∃ pos blocks t st m,
      Group dt 8 pos ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) (blocks+4) =
        some (KA.nodeFind, frame t st (blob pa dt :: m)) ∧
      Recursive t (rootQuery pa dt) ∧ Slice st 0xe50 pa dt pos ∧ PublishedFrom pa dt m img := by
  obtain ⟨pos,n,u,s,m,g,h,live,slice,pub⟩ := rootFields i k ok path mapped hn child f text
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  obtain ⟨t,b,state⟩ := descend c (rootReader i ok mapped pub.descriptor) live slice g.last.1 (child pos g)
  exact ⟨pos,n,t,s,m,g,Program.chain h b,state,slice,pub⟩

theorem firstDescent (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (child : HasChild dt) (short : ShortKeys dt) :
    ∃ pos blocks t st m,
      Group dt 8 pos ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) (blocks+4) =
        some (KA.nodeFind, frame t st (blob pa dt :: m)) ∧
      Recursive t (rootQuery pa dt) ∧ Slice st 0xe50 pa dt pos ∧ PublishedFrom pa dt m img := by
  have ok := i.tailFits linked.tailLayout fits space
  exact descendWith i k ok linked.key mapped hn child (i.handoffFile k)
    fun _ pub => shortTexts (rootReader i ok mapped pub.descriptor) short

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootDescent (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (hn : NoLeadingNop dt) (child : HasChild dt) (short : ShortKeys dt) :
    ∃ pos blocks, Group dt 8 pos ∧ token dt pos = 1 ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.nodeFind (blocks+4)) := by
  obtain ⟨pos,blocks,_,_,_,g,h,_⟩ := firstDescent i k linked fits space args.mapped hn child short
  exact ⟨pos,blocks,g,child pos g,i.bootSegment k a args linked fits space h⟩

end M0.Runtime.Node.Property
