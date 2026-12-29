import M0.DeviceTree.Node.Shape
import M0.DeviceTree.Node.DescendPop

/-! Execute the first recursive call, return the component "chosen"
from its iterator, then load and check the actual FDT_BEGIN_NODE.
The final cursor points to the child's tag and its name starts at +4. -/

namespace M0.Runtime.Node.Descendant
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris M0.Runtime.Node.Property
set_option maxHeartbeats 500000
set_option maxRecDepth 65536

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image} {j : Nat} {r : RegMap}
    {st : Bytes} {m : Memory}

theorem arguments_eq (h : Recursive r (rootQuery pa dt)) : args r = r := by
  dsimp only [args]
  rw [set_known r _ _ h.sp, set_known r 10 rootOut h.buf, set_known r _ _ h.cursor,
    set_known r 12 (Find.keyVA+1) h.key, set_known r 13 6 h.len, set_known r _ _ h.tree]

theorem component {bank : RamBank} (inside : localBank.Within bank)
    (above : localBank.limit ≤ pa.toNat) (key : Find.key img = Fdt.ascii "/chosen")
    (pub : PublishedFrom pa dt m img) (h : Recursive r (rootQuery pa dt))
    (s : Slice st 0xe50 pa dt j) :
    ∃ t st', program.run bank KA.nodeFind (frame r st (blob pa dt :: m)) 23 =
      some ((rv_pc% KA.nodeFind [38]), frame t st' (blob pa dt :: m)) ∧ Piece t ∧
      Slice st' 0xe50 pa dt j := by
  obtain ⟨rest,rfl⟩ := pub
  let tail := ⟨Rust.PostFdt.globalPA,56,Find.raw pa dt⟩ :: rest
  let c : Context := ⟨bank,blob pa dt,tail,inside,above⟩
  obtain ⟨u,st',a,pre,p,n⟩ := splitPath c r st (roBytes img)
  rw [arguments_eq h, label_eq key] at a
  obtain ⟨b,last⟩ := back c (blob pa dt :: ⟨initRoPA,initRoSize,roBytes img⟩ :: tail) pre
  exact ⟨_,_,Program.chain a b,last,p.trans s.ptr,n.trans s.len⟩

def entered (r : RegMap) (pa : PAddr) (dt : File) (j : Nat) :=
  (tokenRegs r (address pa dt j) (Property.available dt j)).set 12 0x1000000

structure Opened (t : RegMap) (pa : PAddr) (dt : File) (j : Nat) : Prop extends Piece t where
  start : t.get 21 = address pa dt j
  total : t.get 23 = Property.available dt j
  skip : t.get 25 = 0

theorem header (c : Context) (reader : Reader c.bank m pa dt)
    (slice : Slice st 0xe50 pa dt j) (piece : Piece r)
    (room : j+4 ≤ Fdt.word dt 36) (tag : token dt j = 1) :
    program.run c.bank (rv_pc% KA.nodeFind [38]) (frame r st m) 3 =
      some ((rv_pc% KA.nodeFind [67]), frame (entered r pa dt j) st m) ∧
      Opened (entered r pa dt j) pa dt j := by
  have a := lengthCheck c m piece.slice _ slice.len (by rw [available_eq reader]; omega)
  have h := reader.tag room tag (by decide) st
  have b := beginToken c piece.slice (Property.available dt j) _ slice.ptr ⟨h.hi,h.b1,h.b2,h.lo⟩
  have d := dispatch c r st m (Property.available dt j) (address pa dt j)
  exact ⟨Program.chain (Program.chain a b) d,⟨⟨piece.sp,piece.slice,piece.key,piece.len,
    piece.tree,piece.out⟩,rfl,rfl,rfl⟩⟩

def atChild := rv_pc% KA.nodeFind [67]

variable [platform : Board] (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem enterChild (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (child : HasChild dt) (keys : SupportedKeys img dt) :
    ∃ pos blocks t st m,
      Group dt 8 pos ∧ token dt pos = 1 ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k)) (blocks+30) =
        some (atChild, frame t st (blob pa dt :: m)) ∧ Opened t pa dt pos ∧
      Slice st 0xe50 pa dt pos ∧ PublishedFrom pa dt m img := by
  have ok := i.tailFits linked.tailLayout fits space
  obtain ⟨pos,blocks,r,s,m,g,a,recArgs,slice,pub⟩ := asciiDescent i k linked fits space mapped hn child keys
  let c : Context := ⟨i.config.ram, blob pa dt, m, (bounds i ok).1, (bounds i ok).2⟩
  obtain ⟨u,st,b,piece,cur⟩ := component (bounds i ok).1 (bounds i ok).2 linked.key pub recArgs slice
  have reader := rootReader i ok mapped pub.descriptor
  obtain ⟨d,post⟩ := header c reader cur piece g.last.1 (child pos g)
  have chain := Program.chain a (Program.chain b d)
  exact ⟨pos,blocks,_,st,m,g,child pos g,chain,post,cur,pub⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootFirstChild (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config) (shape : supportedRoot img dt = true) :
    ∃ pos blocks, Group dt 8 pos ∧ token dt pos = 1 ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img atChild (blocks+30)) := by
  obtain ⟨hn,child,keys⟩ := supportedRoot_ok shape
  obtain ⟨pos,blocks,_,_,_,g,t,h,_⟩ := enterChild i k linked fits space args.mapped hn child keys
  exact ⟨pos,blocks,g,t,i.bootSegment k a args linked fits space h⟩

end M0.Runtime.Node.Descendant
