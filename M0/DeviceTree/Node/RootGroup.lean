import M0.DeviceTree.Node.Loop
import M0.DeviceTree.Node.Short

/-! The first recursive descent does not depend on a fixed number,
order, spelling or payload size of root properties. The group boundary
is obtained from the decoded FDT rather than a machine-code trace. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def rootQuery (pa : PAddr) (dt : File) : Query :=
  ⟨rootOut, Find.keyVA + 1, 6, Find.ptr pa dt + 8, Find.length pa dt - 8⟩

def ShortKeys (dt : File) : Prop :=
  ∀ pos key, Reaches dt 8 pos → Item dt pos key → Name.ShortAscii key

def HasChild (dt : File) : Prop := ∀ pos, Group dt 8 pos → token dt pos = 1

theorem HasChild.noNop {dt : File} {n : Nat} (h : HasChild dt) (g : Group dt 8 n) :
    NoRootNop dt := by
  change token dt 8 ≠ 4
  have t := h n g
  cases g with
  | stop => omega
  | step item _ => have := item.tag; omega

theorem shortTexts {bank : RamBank} {m : Memory} {pa : PAddr} {dt : File}
    (reader : Reader bank m pa dt) (short : ShortKeys dt) : Texts bank m pa dt 8 := by
  intro j key reach item
  have := item.inside
  have := reader.endOk
  exact Name.shortText (pos := Fdt.word dt 12 + keyOff dt j) (len := Fdt.word dt 32 - keyOff dt j)
    item.valid (short j key reach item) (by omega) reader.file

theorem firstSlice {bank : RamBank} {m : Memory} {pa : PAddr} {dt : File} {st : Bytes}
    (reader : Reader bank m pa dt) (room : 8 ≤ Fdt.word dt 36)
    (s : View st (Find.ptr pa dt) (Find.length pa dt)) : Slice st 0xe50 pa dt 8 := by
  constructor
  · rw [s.slice, Find.ptr, applyWord_eq, Find.base_eq, address, Name.location,
      BitVec.ofNat_add, ← Find.start_eq, BitVec.ofNat_toNat, BitVec.add_assoc]
    rfl
  rw [s.len]
  apply BitVec.eq_of_toNat_eq
  rw [available_eq reader, BitVec.toNat_sub, Find.length_eq]
  change (2^64 - 8 + Fdt.word dt 36)%(2^64) = _
  have := reader.small
  have := reader.structOk
  omega

variable {dt : File} {pa : PAddr} {fw : Nat}

theorem rootGroup {machine : MachineConfig} (i : Input machine dt pa fw) (hn : NoLeadingNop dt) :
    (∃ pos, Group dt 8 pos) ∧ Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size := by
  obtain ⟨_,_,_,hs,he,hz,ht,a,e,hw⟩ := rootWalk i hn
  exact ⟨ofWalk hs he hz ht a (by decide) hw,e⟩

variable [platform : Board] (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}

theorem rootReader (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (hn : NoLeadingNop dt) {m : Memory} (pub : Published pa dt m) :
    Reader i.config.ram (blob pa dt :: m) pa dt :=
  ⟨Name.record i ok pub, fun st => byteFile i (bounds i ok).2 mapped st m,
    i.structureBounds.2.2,(rootGroup i hn).2,by omega⟩

theorem rootFields (ok : i.tailOK img = true) (path : Find.key img = Fdt.ascii "/chosen")
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (child : HasChild dt) (f : RegFile)
    (text : ∀ m, PublishedFrom pa dt m img → Texts i.config.ram (blob pa dt :: m) pa dt 8) :
    ∃ pos blocks t st m,
      Group dt 8 pos ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img f) blocks =
        some (KA.nodeFind + 0x38c, frame t st (blob pa dt :: m)) ∧
      Live t (rootQuery pa dt) ∧ Slice st 0xe50 pa dt pos ∧ PublishedFrom pa dt m img := by
  obtain ⟨pos,g⟩ := (rootGroup i hn).1
  obtain ⟨r,st,m,boot,cur,v,out,pub⟩ := scanRoot i k ok path mapped hn f
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  have reader := rootReader i ok mapped hn pub.descriptor
  have size : 12 ≤ (Find.length pa dt).toNat := by rw [Find.length_eq]; exact g.room
  obtain ⟨a,b⟩ := firstTag i (bounds i ok).2 mapped hn (child.noNop g) st m
  have start := readTag c cur v size a b
  have ready : Live (beforeProperty r (Find.ptr pa dt) (Find.length pa dt) (rootTag dt))
      (rootQuery pa dt) :=
    ⟨cur.sp,cur.slice,cur.tree,rfl,rfl,out,cur.key,cur.len,rfl,cur.remaining⟩
  have s := firstSlice reader (by have := g.room; omega) v
  obtain ⟨_,u,st',h,live,q,_⟩ := loop c reader ready s g (text m pub)
  have done := classify c live.slice live.prop q.ptr
    (reader.tag g.last.1 (child pos g) (by decide) st') (.inl rfl)
  exact ⟨pos,_,_,_,m,g,Program.chain (Program.chain boot start) (Program.chain h done),
    live.dispatch _ _,q,pub⟩

theorem firstFields (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (child : HasChild dt) (short : ShortKeys dt) :
    ∃ pos blocks t st m,
      Group dt 8 pos ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) blocks =
        some (KA.nodeFind + 0x38c, frame t st (blob pa dt :: m)) ∧
      Live t (rootQuery pa dt) ∧ Slice st 0xe50 pa dt pos ∧ PublishedFrom pa dt m img := by
  have ok := i.tailFits linked.tailLayout fits space
  exact rootFields i k ok linked.key mapped hn child (i.handoffFile k)
    fun _ pub => shortTexts (rootReader i ok mapped hn pub.descriptor) short

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootFields (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config)
    (hn : NoLeadingNop dt) (child : HasChild dt) (short : ShortKeys dt) :
    ∃ pos blocks, Group dt 8 pos ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img (KA.nodeFind + 0x38c) blocks) := by
  obtain ⟨pos,blocks,_,_,_,g,h,_⟩ := firstFields i k linked fits space args.mapped hn child short
  exact ⟨pos,blocks,g,i.bootSegment k a args linked fits space h⟩

end M0.Runtime.Node.Property
