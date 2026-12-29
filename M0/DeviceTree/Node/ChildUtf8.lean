import M0.DeviceTree.Node.ChildLoop

/-! The child name is passed to the actual UTF-8 validator. Reaching
this call does not require the child name to be ASCII. Its successful
return follows for an ASCII name with the required ELF constant. -/

namespace M0.Runtime.Node.Descendant
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris M0.Runtime.Node.Property
set_option maxHeartbeats 900000
set_option maxRecDepth 32768

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image} {j n : Nat} {r : RegMap}
    {st : Bytes} {m : Memory} {key : Fdt.Name}

def spill (st : Bytes) := write (write st 0xbb8 8 6) 0xbb0 8 (Find.keyVA+1)

def validation (r : RegMap) (p : PAddr) (n : Nat) :=
  let r := (r.set 12 (Name.index n)).set 10 (KA.sp - 0x33f0)
  let r := (r.set 11 p).set 1 ((rv_pc% KA.nodeFind [102]) + 0x3000)
  r.set 1 (rv_pc% KA.nodeFind [104])

theorem call (c : Context) (st : Bytes) (m : Memory) (h : CString r pa dt j n) :
    program.run c.bank found (frame r st m) 1 =
      some (KA.fromUtf8, frame (validation r (address pa dt (j+4)) n) (spill st) m) := by
  let p := address pa dt (j+4)
  let u := ((r.set 2 (KA.sp - 0x3490)).set 12 (Name.count n)).set 13 p
  have hu : u = r := by
    simp only [u,p,set_known r _ _ h.sp,set_known r _ _ h.neg,set_known r _ _ h.start]
  have pos : applyWord (· - ·) 0 (Name.count n) = Name.index n := by
    simp [applyWord_eq, Name.count, Name.index]
  rw [one Blocks.nodeFind_at97]
  simp only [sites, Blocks.nodeFind_at97, basic, Option.getD_some]
  rw [Ascii.save c 2 11 0xb70 72 (rv_pc% KA.nodeFind [98]) (by exact h.sp) (by decide)
        (by decide +kernel),
      Ascii.save c 2 10 0xb70 64 (rv_pc% KA.nodeFind [99]) (by exact h.sp) (by decide)
        (by decide +kernel), h.len,h.key]
  change Early.run _ (frame r (spill st) m) _ _ = _
  conv => lhs; rw [← hu]
  simp only [u]
  rw [core (rv_pc% KA.nodeFind [100]) 12 (applyWord (· - ·) 0 (Name.count n)),pos,
      core (rv_pc% KA.nodeFind [101]) 10 (KA.sp - 0x33f0),
      core (rv_pc% KA.nodeFind [102]) 11 (applyWord (· + ·) 0 p),
      show applyWord (· + ·) 0 p = p by simp [applyWord_eq]]
  change Early.run _ (frame (((u.set 12 _).set 10 _).set 11 _) _ _) _ _ = _
  rw [hu]
  rfl

theorem argsUtf8 (h : CString r pa dt j n) :
    Ascii.Call (validation r (address pa dt (j+4)) n) 0xb70 0xc10 (address pa dt (j+4)) n :=
  ⟨h.sp,rfl,rfl,rfl,by change (rv_pc% KA.nodeFind [104]).toNat % 2 = 0; decide +kernel,
    by decide,by decide,by decide,by decide,by decide +kernel⟩

def scanBlocks (b : Nat) (key : Fdt.Name) := b + 34 + 2*key.length

variable [platform : Board] (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem childCall (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39)
    (shape : supportedRoot img dt = true) :
    ∃ pos key blocks r st m,
      Group dt 8 pos ∧ token dt pos = 1 ∧ childName dt pos = some key ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k))
        (scanBlocks blocks key) =
        some (KA.fromUtf8, frame (validation r (address pa dt (pos+4)) key.length)
          (spill st) (blob pa dt :: m)) ∧ CString r pa dt pos key.length ∧
      Slice st 0xe50 pa dt (pos+4) ∧ PublishedFrom pa dt m img := by
  have ok := i.tailFits linked.tailLayout fits space
  obtain ⟨hn,child,keys⟩ := supportedRoot_ok shape
  obtain ⟨pos,key,b,u,s,m,g,valid,a,h,cur,pub⟩ := scanned i k linked fits space mapped hn child keys
  let c : Context := ⟨i.config.ram,blob pa dt,m,(bounds i ok).1,(bounds i ok).2⟩
  have chain := Program.chain a (call c s (blob pa dt :: m) h)
  rw [show b+30+(2+(2*key.length+1))+1 = scanBlocks b key by unfold scanBlocks; omega] at chain
  exact ⟨pos,key,b,u,s,m,g,child pos g,valid,chain,h,cur,pub⟩

theorem childText (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39)
    (pub : PublishedFrom pa dt m img) (valid : childName dt j = some key)
    (ascii : SupportedName img key) :
    Ascii.Text i.config.ram (blob pa dt :: m) (address pa dt (j+4)) key.length := by
  have bound := i.structureBounds.2.2
  obtain ⟨room,bytes⟩ := Name.keyBytes (dt := dt) (pos := Fdt.word dt 8 + (j+4))
    (len := Fdt.word dt 36 - (j+4)) valid
  refine Ascii.textFile i (bounds i ok).2 mapped m (Fdt.word dt 8 + (j+4)) key.length
    (by omega) ?_ ?_
  · intro n hn
    have := ascii.1 _ (bytes n hn)
    simp only [Dtb.byte, BitVec.toNat_ofNat]
    omega
  intro long st
  obtain ⟨rest,rfl⟩ := pub
  exact Ascii.maskRead (bounds i ok).1 (bounds i ok).2 st (roBytes img)
    (⟨Rust.PostFdt.globalPA,56,Find.raw pa dt⟩ :: rest) (ascii.2 long)

def ChildAscii (img : Image) (dt : File) : Prop :=
  ∀ pos key, Group dt 8 pos → childName dt pos = some key → SupportedName img key

def returnedPC := rv_pc% KA.nodeFind [104]

theorem parsed (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39)
    (shape : supportedRoot img dt = true) (ascii : ChildAscii img dt) :
    ∃ pos key blocks r st m t st',
      Group dt 8 pos ∧ token dt pos = 1 ∧ childName dt pos = some key ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) blocks =
        some (returnedPC, frame t st' (blob pa dt :: m)) ∧
      Ascii.Result (validation r (address pa dt (pos+4)) key.length) t (spill st) st'
        0xb70 0xc10 (address pa dt (pos+4)) key.length ∧
      CString r pa dt pos key.length ∧ Slice st 0xe50 pa dt (pos+4) ∧ PublishedFrom pa dt m img := by
  have ok := i.tailFits linked.tailLayout fits space
  obtain ⟨pos,key,b,u,s,m,g,tag,hk,a,h,cur,pub⟩ := childCall i k linked fits space mapped shape
  let c : Context := ⟨i.config.ram,blob pa dt,m,(bounds i ok).1,(bounds i ok).2⟩
  have text := childText i ok mapped pub hk (ascii pos key g hk)
  obtain ⟨n,t,st',d,post⟩ := Ascii.run c (st := spill s) text (argsUtf8 h)
  have chain := Program.chain a d
  exact ⟨pos,key,_,u,s,m,t,st',g,tag,hk,chain,post,h,cur,pub⟩

/-- Locate the first non-property by its padded DTB length. The
padding arithmetic comes from the file format, independently of the
number of machine blocks used by the parser. -/
def boundary (dt : File) (pos : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if token dt pos = 3 then boundary dt (afterItem dt pos) n else some pos

omit platform in
theorem boundary_eq {pos stop fuel : Nat} (g : Group dt pos stop)
    (enough : Fdt.word dt 36 < pos + 4 * (fuel+1)) :
    boundary dt pos fuel = some stop := by
  induction g generalizing fuel with
  | stop room t =>
    cases fuel with
    | zero => omega
    | succ fuel => rw [boundary,ite_eq_right (by omega)]
  | step item tail ih =>
    have room := item.fits
    unfold afterItem at room
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [boundary,ite_eq_left item.tag]
      exact ih (by unfold afterItem; omega)

/-- A check on the DTB and ELF bytes only. -/
def supportedChild (img : Image) (dt : File) : Bool :=
  supportedRoot img dt &&
    ((boundary dt 8 (Fdt.word dt 36 / 4)).bind (childName dt)).any (accepts img)

omit platform in
theorem supportedChild_ok (ok : supportedChild img dt = true) :
    supportedRoot img dt = true ∧ ChildAscii img dt := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨a,?_⟩
  intro pos key g valid
  have eq : boundary dt 8 (Fdt.word dt 36 / 4) = some pos := boundary_eq g (by omega)
  rw [eq, Option.bind_some, valid] at b
  change accepts img key = true at b
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at b
  exact ⟨b.1,fun long => b.2.resolve_left (Nat.not_lt.mpr long)⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootScan (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config) (shape : supportedRoot img dt = true) :
    ∃ pos key blocks, Group dt 8 pos ∧ childName dt pos = some key ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.fromUtf8 (scanBlocks blocks key)) := by
  obtain ⟨pos,key,b,_,_,_,g,_,hk,h,_⟩ := childCall i k linked fits space args.mapped shape
  exact ⟨pos,key,b,g,hk,i.bootSegment k a args linked fits space h⟩

theorem bootParsed (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config) (shape : supportedRoot img dt = true)
    (ascii : ChildAscii img dt) :
    ∃ pos key blocks, Group dt 8 pos ∧ childName dt pos = some key ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img returnedPC blocks) := by
  obtain ⟨pos,key,b,_,_,_,_,_,g,_,hk,h,_⟩ := parsed i k linked fits space args.mapped shape ascii
  exact ⟨pos,key,b,g,hk,i.bootSegment k a args linked fits space h⟩

theorem bootChildName (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config) (shape : supportedChild img dt = true) :
    ∃ pos key blocks, Group dt 8 pos ∧ childName dt pos = some key ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img returnedPC blocks) := by
  obtain ⟨root,ascii⟩ := supportedChild_ok shape
  exact bootParsed i k a args linked fits space root ascii

end M0.Runtime.Node.Descendant
