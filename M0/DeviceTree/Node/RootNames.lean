import M0.DeviceTree.Node.Descent
import M0.DeviceTree.Ascii.File

/-! Validate the full range of ASCII property names. The machine's
wide path reads the mask constant from the ELF image. We require it
only when a property name is long enough to take that path. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def SupportedName (img : Image) (key : Fdt.Name) : Prop :=
  (∀ x ∈ key, x < 128) ∧ (16 ≤ key.length → read (roBytes img) Ascii.maskOffset 8 = Ascii.mask)

def SupportedKeys (img : Image) (dt : File) : Prop :=
  ∀ pos key, Reaches dt 8 pos → Item dt pos key → SupportedName img key

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image}

theorem supportedText [win : Runtime.Stack.Window] {machine : MachineConfig}
    (i : Input machine dt pa fw) (inside : Runtime.Stack.localBank.Within i.config.ram)
    (above : Runtime.Stack.localBank.limit ≤ pa.toNat) (mapped : pa.toNat + dt.size ≤ 2^39)
    (endOk : Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size)
    {m : Memory} (pub : PublishedFrom pa dt m img) {j : Nat} {key : Fdt.Name}
    (item : Item dt j key) (ok : SupportedName img key) :
    Ascii.Text i.config.ram (blob pa dt :: m) (keyVA pa dt (keyOff dt j)) key.length := by
  have start := item.inside
  obtain ⟨room,bytes⟩ := Name.keyBytes (dt := dt) (pos := Fdt.word dt 12 + keyOff dt j)
    (len := Fdt.word dt 32 - keyOff dt j) item.valid
  refine Ascii.textFile i above mapped m (Fdt.word dt 12 + keyOff dt j) key.length
    (by omega) ?_ ?_
  · intro n hn
    have := ok.1 _ (bytes n hn)
    simp only [Dtb.byte, BitVec.toNat_ofNat]
    omega
  intro long st
  obtain ⟨rest,rfl⟩ := pub
  exact Ascii.maskRead inside above st (roBytes img)
    (⟨Rust.PostFdt.globalPA,56,Find.raw pa dt⟩ :: rest) (ok.2 long)

variable [platform : Board] (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem asciiDescent (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (child : HasChild dt) (keys : SupportedKeys img dt) :
    ∃ pos blocks t st m,
      Group dt 8 pos ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) (blocks+4) =
        some (KA.nodeFind, frame t st (blob pa dt :: m)) ∧
      Recursive t (rootQuery pa dt) ∧ Slice st 0xe50 pa dt pos ∧ PublishedFrom pa dt m img := by
  have ok := i.tailFits linked.tailLayout fits space
  refine descendWith i k ok linked.key mapped hn child (i.handoffFile k) ?_
  intro m pub j key reach item
  exact supportedText i (bounds i ok).1 (bounds i ok).2 mapped i.tableBounds.2
    pub item (keys j key reach item)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootAscii (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (hn : NoLeadingNop dt) (child : HasChild dt) (keys : SupportedKeys img dt) :
    ∃ pos blocks, Group dt 8 pos ∧ token dt pos = 1 ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.nodeFind (blocks+4)) := by
  obtain ⟨pos,blocks,_,_,_,g,h,_⟩ := asciiDescent i k linked fits space args.mapped hn child keys
  exact ⟨pos,blocks,g,child pos g,i.bootSegment k a args linked fits space h⟩

end M0.Runtime.Node.Property
