import M0.DeviceTree.Node.Chosen

/-! A full, parametric path from find_node through the first FDT
component. The next token will be compared against "chosen". -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

structure Cursor (r : RegMap) (p n : PAddr) : Prop where
  sp : r.get 2 = KA.sp - 0x3340
  slice : r.get 9 = KA.sp - 0x31b0
  tree : r.get 18 = KA.deviceTree
  word : r.get 13 = 4
  start : r.get 21 = p
  key : r.get 22 = Find.keyVA + 1
  total : r.get 23 = n
  len : r.get 24 = 6
  off : r.get 25 = 0
  remaining : r.get 26 = n-8
  limit : r.get 27 = n+(-4)

theorem suffix (c : Context) {r : RegMap} {st : Bytes} (m : Memory) {p n : PAddr}
    (h : Utf8 r st p n) (s : Slash st) (ptr : p+4 ≠ 0) :
    ∃ r' st', program.run c.bank afterRoot (frame (nextRegs r p n) (nextStack st p n) m) 27 =
        some (nextToken, frame r' st' m) ∧ Cursor r' p n ∧ View st' p n ∧
      r'.get 8 = r.get 8 := by
  have v := view h s
  have a := Program.chain (compareEmpty c m h) (Unit.emptyName c r st m p n)
  have b := Program.chain (choose c r m v ptr)
    (keySuffix c (r := Unit.returned r p n) m v rfl)
  refine ⟨_, _, Program.chain a b, ?_, v, rfl⟩
  exact ⟨rfl, rfl, h.tree, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem scanRoot (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (f : RegFile) :
    ∃ r st m, program.run i.config.ram KA.nodeFind (i.tailStart k img f) 60 =
        some (nextToken, frame r st (blob pa dt :: m)) ∧
      Cursor r (Find.ptr pa dt) (Find.length pa dt) ∧
      View st (Find.ptr pa dt) (Find.length pa dt) ∧ r.get 8 = rootOut ∧ PublishedFrom pa dt m img := by
  have bound := i.structureBounds.2.2
  have size := (firstToken i).1
  have ptr : Find.ptr pa dt + 4 ≠ 0 := by
    intro he
    have hv := congrArg BitVec.toNat he
    simp [Find.ptr, applyWord_eq, Find.base_eq, Find.start_eq, Rust.linearVA] at hv
    omega
  obtain ⟨r, st, m, h, u, s, out, pub⟩ := opened i k ok key mapped hn f
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  obtain ⟨r', st', b, cursor, v, hout⟩ := suffix c (blob pa dt :: m) u s ptr
  exact ⟨r', st', m, Program.chain h b, cursor, v, hout.trans out, pub⟩

theorem scan (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) :
    ∃ r st m, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) 60 =
        some (nextToken, frame r st (blob pa dt :: m)) ∧
      Cursor r (Find.ptr pa dt) (Find.length pa dt) ∧
      View st (Find.ptr pa dt) (Find.length pa dt) ∧ r.get 8 = rootOut ∧ PublishedFrom pa dt m img :=
  scanRoot i k (i.tailFits linked.tailLayout fits space) linked.key mapped hn (i.handoffFile k)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootScan (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img nextToken 60) := by
  obtain ⟨_, _, _, h, _⟩ := scan i k linked fits space mapped hn
  exact i.bootSegment k a args linked fits space h

end M0.Runtime.Node
