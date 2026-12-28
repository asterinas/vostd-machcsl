import M0.DeviceTree.Node.ChildName
import M0.DeviceTree.Node.ChildScan
import M0.DeviceTree.Node.ChildTrim

/-! Combine the structural termination proof with the compiled byte
loop. The first child's name and its length need not be known in advance. -/

namespace M0.Runtime.Node.Descendant
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris M0.Runtime.Node.Property
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image} {j : Nat} {r : RegMap}
    {st : Bytes} {m : Memory} {key : Fdt.Name}

structure CString (t : RegMap) (pa : PAddr) (dt : File) (j n : Nat) : Prop extends Piece t where
  start : t.get 13 = address pa dt (j+4)
  neg : t.get 12 = Name.count n
  total : t.get 23 = Property.available dt j

theorem parseName (c : Context) (reader : Reader c.bank m pa dt)
    (st : Bytes) (post : Opened r pa dt j) (valid : childName dt j = some key) :
    ∃ t st', program.run c.bank atChild (frame r st m) (2 + (2 * key.length + 1)) =
        some (found, frame t st' m) ∧
      CString t pa dt j key.length ∧ Slice st' 0xe50 pa dt (j+4) := by
  let p := address pa dt j
  let n := Property.available dt j
  let pos := Fdt.word dt 8 + (j+4)
  let left := Fdt.word dt 36 - (j+4)
  have hl : key.length < left := (Name.keyBytes (pos := pos) (len := left) valid).1
  have bound := reader.structOk
  have small := reader.small
  have room : 4 < (Property.available dt j).toNat := by rw [available_eq reader]; omega
  have a := atName c st m post room
  dsimp only at a
  let u := readyRegs r p n
  let s := changed st p n
  have start : p+4 = address pa dt (j+4) := addr_add pa dt j 4
  have len : n+(-4) = Property.available dt (j+4) := by
    apply BitVec.eq_of_toNat_eq
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub, available_eq reader]
    change (2^64 - 4 + (Fdt.word dt 36 - j))%(2^64) = _
    rw [available_eq reader]
    omega
  have lim : u.get 23 = Name.index (0 + left + 4) := by
    change r.get 23 = _
    rw [post.total,Property.available,show Fdt.word dt 36 - j = 0 + left + 4 by omega]
  have ptr : u.get 14 = Name.location pa pos := start
  obtain ⟨z,b,h⟩ := scanBytes (win := Runtime.Stack.Window.initial) s m (reader.file s)
    (r := u) (j := pos) (used := 0) (left := left) ptr rfl lim post.skip
    (by omega) (by unfold pos left; omega) valid
  rw [Nat.zero_add] at h
  have kept (d : Reg) (x : d ≠ 12 := by decide) (y : d ≠ 14 := by decide)
      (w : d ≠ 15 := by decide) : z.get d = u.get d := h.kept d x y w
  have run := Program.chain a b
  refine ⟨z,s,run,⟨⟨(kept 2).trans post.sp,(kept 9).trans post.slice,(kept 10).trans post.key,
    (kept 11).trans post.len,(kept 18).trans post.tree,(kept 8).trans post.out⟩,
    (kept 13).trans start,h.length,(kept 23).trans post.total⟩,?_,?_⟩
  · simp (disch := decide +kernel) only [s, changed, read_other, read_write, start]
  simp only [s, changed, read_write, len]

variable [platform : Board] (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem scanned (linked : Linked img) (fits : img.fits i.config = true)
    (space : room i.config) (mapped : pa.toNat + dt.size ≤ 2^39) (hn : NoLeadingNop dt)
    (child : HasChild dt) (keys : SupportedKeys img dt) :
    ∃ pos key blocks t st m,
      Group dt 8 pos ∧ childName dt pos = some key ∧
      program.run i.config.ram KA.nodeFind (i.tailStart k img (i.handoffFile k))
        (blocks+30+(2+(2*key.length+1))) =
        some (found, frame t st (blob pa dt :: m)) ∧ CString t pa dt pos key.length ∧
      Slice st 0xe50 pa dt (pos+4) ∧ PublishedFrom pa dt m img := by
  have ok := i.tailFits linked.tailLayout fits space
  obtain ⟨pos,blocks,u,s,m,g,tag,a,h,_,pub⟩ := enterChild i k linked fits space mapped hn child keys
  obtain ⟨key,valid⟩ := nameExists i hn g tag
  let c : Context := ⟨i.config.ram,blob pa dt,m,(bounds i ok).1,(bounds i ok).2⟩
  obtain ⟨t,st,b,last,cur⟩ := parseName c (rootReader i ok mapped hn pub.descriptor) s h valid
  have chain := Program.chain a b
  exact ⟨pos,key,blocks,t,st,m,g,valid,chain,last,cur,pub⟩

end M0.Runtime.Node.Descendant
