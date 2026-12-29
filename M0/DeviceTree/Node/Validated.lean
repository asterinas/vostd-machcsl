import M0.DeviceTree.Node.Short
import M0.DeviceTree.Node.NamePop

/-! End-to-end return of the first name to the property parser. The
general theorem separates the UTF-8 path's byte requirements from
the parser. For short ASCII names the DTB alone suffices. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem validatedWith (ok : i.tailOK img = true) (path : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3) (f : RegFile)
    (text : ∀ key m, Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key →
      Published pa dt m →
      Ascii.Text i.config.ram (blob pa dt :: m) (Name.location pa (Name.start dt)) key.length) :
    ∃ key blocks r st m t st', Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) (nameBlocks key + blocks) =
        some ((rv_pc% KA.nodeProperty [86]), frame t st' (blob pa dt :: m)) ∧
      Name.Output r t st st' 0xc80 (Name.location pa (Name.start dt)) key.length ∧
      StringArgs pa dt r st ∧ Published pa dt m := by
  obtain ⟨key,r,st,m,u,hk,run,called,args,pub⟩ := atName i k ok path mapped hn hp f
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have even : (r.get 1).toNat % 2 = 0 := by rw [args.link]; decide +kernel
  obtain ⟨blocks,t,st',h,out⟩ := Name.finish c.window (st := st) (by decide) (by decide)
    (by decide +kernel) even called (text _ _ hk pub)
  rw [args.link] at h
  exact ⟨key,blocks,r,st,m,t,st',hk,Program.chain run h,out,args,pub⟩

theorem validated (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (hp : rootTag dt = 3)
    (short : ∀ key, Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key → Name.ShortAscii key) :
    ∃ key blocks r st m t st', Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k))
        (nameBlocks key + blocks) =
        some ((rv_pc% KA.nodeProperty [86]), frame t st' (blob pa dt :: m)) ∧
      Name.Output r t st st' 0xc80 (Name.location pa (Name.start dt)) key.length ∧
      StringArgs pa dt r st ∧ Published pa dt m := by
  have ok := i.tailFits linked.tailLayout fits space
  exact validatedWith i k ok linked.key mapped hn hp (i.handoffFile k)
    fun key m hk _ => Name.firstText i (bounds i ok).2 mapped hn hp m hk (short key hk)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootValidated (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (hn : NoLeadingNop dt) (hp : rootTag dt = 3)
    (short : ∀ key, Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key → Name.ShortAscii key) :
    ∃ key blocks, Fdt.cstr dt (Name.start dt) (Name.budget dt) = some key ∧
      i.bootTo k a img
        (i.segmentPoint (GF := GF) k img (rv_pc% KA.nodeProperty [86]) (nameBlocks key + blocks)) := by
  obtain ⟨key, blocks, _, _, _, _, _, hk, h, _⟩ :=
    validated i k linked fits space args.mapped hn hp short
  exact ⟨key, blocks, hk, i.bootSegment k a args linked fits space h⟩

end M0.Runtime.Node.Property
