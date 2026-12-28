import M0.DeviceTree.Node.NameCall
import M0.DeviceTree.Node.String

/-! Reach the validation of the first property name. Neither the
name, its length, nor its string-table offset is fixed. The proof
works for the entire DTB byte slice supplied by the boot contract. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

def nameBlocks (key : Fdt.Name) := 78 + 2 * key.length

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem atName (ok : i.tailOK img = true) (path : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) (f : RegFile) :
    ∃ key r st m t, Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) (nameBlocks key) =
        some (KA.fromUtf8, frame t (Name.saved r st 0xc80) (blob pa dt :: m)) ∧
      Name.Called r t 0xc80 (Name.location pa (Name.start dt)) key.length ∧
      StringArgs pa dt r st ∧ Published pa dt m := by
  obtain ⟨r, st, m, h, args, pub⟩ := toString i k ok path mapped hn hp f
  obtain ⟨_, inside, endOk, _, key, valid⟩ := (firstChild i hn).prop hp
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have pass : Name.Args r 0xc80 (Name.nameOff dt) := ⟨args.sp, args.tree, args.name⟩
  obtain ⟨t, reached, called⟩ := Name.atUtf c.window r st (blob pa dt :: m) (by decide)
    (by decide) (by decide +kernel) pass (Name.record i ok pub (Name.saved r st 0xc80))
    (byteFile i (bounds i ok).2 mapped (Name.saved r st 0xc80) m)
    endOk (by omega) inside valid
  refine ⟨key,r,st,m,t,valid,?_,called,args,pub⟩
  rw [nameBlocks, show 78 + 2 * key.length = 72 + (6 + 2 * key.length) by omega]
  exact Program.chain h reached

theorem firstName (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) :
    ∃ key r st m t, Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) (nameBlocks key) =
        some (KA.fromUtf8, frame t (Name.saved r st 0xc80) (blob pa dt :: m)) ∧
      Name.Called r t 0xc80 (Name.location pa (Name.start dt)) key.length ∧
      StringArgs pa dt r st ∧ Published pa dt m :=
  atName i k (i.tailFits linked.tailLayout fits space) linked.key mapped hn hp (i.handoffFile k)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootName (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (hn : NoLeadingNop dt) (hp : rootTag dt = 3) :
    ∃ key, Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.fromUtf8 (nameBlocks key)) := by
  obtain ⟨key, _, _, _, _, hk, h, _⟩ := firstName i k linked fits space args.mapped hn hp
  exact ⟨key, hk, i.bootSegment k a args linked fits space h⟩

end M0.Runtime.Node.Property
