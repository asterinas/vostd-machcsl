import M0.DeviceTree.Node.Advance

/-! The exact handoff state of find_node after opening the root. These
results need a placement bound and a restriction on the initial token,
without any predicate on the outcome of executing the kernel. -/

namespace M0.Runtime.Node
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def afterRoot := rv_pc% KA.nodeFind [131]

def Positioned (pa : PAddr) (dt : File) (s : Early.State) : Prop :=
  s.regs.get 9 = KA.sp - 0x31b0 ∧
  s.regs.get 13 = Rust.linearVA pa + BitVec.ofNat 64 (Fdt.word dt 8 + 8) ∧
  (s.regs.get 12).toNat = Fdt.word dt 36 - 8 ∧
  ∃ st m, s.mem = ⟨initStackPA, initStackSize, st⟩ :: blob pa dt :: m ∧
    read st 0xe50 8 = s.regs.get 13 ∧ read st 0xe58 8 = s.regs.get 12 ∧
    read st 0xcc8 8 = s.regs.get 13 ∧ read st 0xcd0 8 = s.regs.get 12

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem opened (ok : i.tailOK img = true) (key : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) (f : RegFile) :
    ∃ r st m,
      let p := Find.ptr pa dt
      let n := Find.length pa dt
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) 33 =
        some (afterRoot, frame (nextRegs r p n) (nextStack st p n) (blob pa dt :: m)) ∧
      Utf8 r st p n ∧ Slash st ∧ r.get 8 = rootOut ∧ PublishedFrom pa dt m img := by
  obtain ⟨r, st, m, hr, slash, out, pub⟩ := openRoot i k ok key mapped hn f
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have full : 8 ≤ (Find.length pa dt).toNat := by
    rw [Find.length_eq]
    exact (firstToken i).1
  obtain ⟨r', st', a, h, keep, hout⟩ := parseRoot c r st (blob pa dt :: m) (Find.ptr pa dt) _ full
  exact ⟨r', st', m, Program.chain hr a, h, keep slash, hout.trans out, pub⟩

theorem rootSlice (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) 33 =
      some (afterRoot, t) ∧ Positioned pa dt t := by
  obtain ⟨r, st, m, run, _⟩ := opened i k (i.tailFits linked.tailLayout fits space)
    linked.key mapped hn (i.handoffFile k)
  refine ⟨_, run, rfl, ?_, ?_, _, _, rfl, updated st (Find.ptr pa dt) (Find.length pa dt)⟩
  · change Find.ptr pa dt + 8 = _
    have eq : BitVec.ofNat 64 (Fdt.word dt 8) = Find.start pa dt := by
      rw [← Find.start_eq pa dt]
      simp
    rw [Find.ptr, applyWord_eq, Find.base_eq, BitVec.ofNat_add, eq, BitVec.add_assoc]
    rfl
  · change (Find.length pa dt - 8).toNat = _
    have bound := (firstToken i).1
    have size := i.structureBounds.2.2
    rw [BitVec.toNat_sub, Find.length_eq]
    change (2^64 - 8 + Fdt.word dt 36) % (2^64) = _
    omega

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootRoot (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt) :
    i.bootTo k a img (i.segmentPoint (GF := GF) k img afterRoot 33) := by
  obtain ⟨_, h, _⟩ := rootSlice i k linked fits space mapped hn
  exact i.bootSegment k a args linked fits space h

end M0.Runtime.Node
