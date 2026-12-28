import M0.Runtime.Allocation.NodeInfo

/-! A complete accepted child iteration. Starting with a short cpu@
node from the child iterator, package its fields, check status, MMU and
device_type, read the hart ID, increment s0, and ask for the next child.
The next iterator call sees exactly the original non-stack memory and all 80 bytes of its own state. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

open Node.Cpus

structure ChildData (st : Bytes) (pa : PAddr) (dt : File) (j : Nat) : Prop where
  tree : read st 0x3e10 8 = KA.deviceTree
  slice : Node.Property.Slice st 0x3e18 pa dt j

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

variable {pa len : PAddr} {dt : File} {j : Nat} {s : Bytes}

private theorem stackRead (st : Bytes) (m : Memory) (a : PAddr) (off : Nat)
    (hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers a 8 = true)
    (loc : a.toNat - initStackPA.toNat = off) :
    Word (memory st m) a 8 (read st off 8) := by
  rw [memory,head_word (s := Span.mk initStackPA initStackSize st) hit]
  simp only [Span.read,Span.offset,loc]

private theorem field (p : Pack.Packed (memory st m) (memory s m) a len)
    (k : Nat) (hk : k < 3) : read s (0x3e80+8*k) 8 = read st (0x3e10+8*k) 8 := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have src := stackRead st m (wordAt (KA.highPA (sp+0xf0)) k) (0x3e10+8*k)
    (by rcases cases with rfl | rfl | rfl <;> decide +kernel)
    (by rcases cases with rfl | rfl | rfl <;> decide +kernel)
  have dst := stackRead s m (wordAt (Pack.pa+0x48) k) (0x3e80+8*k)
    (by rcases cases with rfl | rfl | rfl <;> decide +kernel)
    (by rcases cases with rfl | rfl | rfl <;> decide +kernel)
  have stored := p.child k (by omega)
  unfold Pack.get at stored
  unfold Word at src dst stored
  rw [src,Option.map_some,Option.getD_some,dst] at stored
  exact (Prod.mk.inj (Option.some.inj stored)).1

theorem ChildData.packed (h : ChildData st pa dt j)
    (p : Pack.Packed (memory st m) (memory s m) a len) : Lookup.Source s pa dt j :=
  ⟨(field p 0 (by decide)).trans h.tree,(field p 1 (by decide)).trans h.slice.ptr,
    (field p 2 (by decide)).trans h.slice.len⟩

theorem NodeInfo.iteration (info : NodeInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh)
    (h : Live r i) (ptr : r.get 20 = a) (tag : Processors.Tag b (memory st m) a len)
    (tr : Traversal b (memory st m)) (src : ChildData st pa dt j) :
    ∃ k t s, program.run b.ram nodePC (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b (i+1) m t s st := by
  obtain ⟨⟨u,mem⟩,left,post⟩ := Pack.toUsable p h ptr tag tr
  obtain ⟨t,eq⟩ := post.rest st m rfl
  change mem = memory t m at eq
  subst mem
  obtain ⟨_,v,s,right,final⟩ := info.accept p post.live post.held post.arg post.link (src.packed post.packed)
  exact ⟨_,v,s,transfer left right,final.prepend (Iterator.Kept.pack post.writes)⟩

/-- A decoded next child, before the first or subsequent loop header.
The caller can supply bytes directly from the read-only image and DTB. -/
structure Child (b : BootConfig) (m : Memory) (st : Bytes) (pa : PAddr) (dt : File) (j : Nat)
    (a len : PAddr) : Prop extends ChildData st pa dt j where
  ptr : read st 0x3e00 8 = a
  size : read st 0x3e08 8 = len
  nz : a ≠ 0
  lo : 3 < len.toNat
  hi : len.toNat ≤ 15
  cpu : ∀ t, Cpu b (memory t m) a
  mark : ∀ t, Byte b (memory t m) (a+3) 64
  key : ∀ t, Cpu b (memory t m) Processors.key

theorem Child.node (h : Child b m st pa dt j a len) : Word (memory st m) childPA 8 a := by
  rw [← h.ptr]
  exact stackRead st m childPA 0x3e00 (by decide +kernel) (by decide +kernel)

theorem Child.tag (h : Child b m st pa dt j a len) : Processors.Tag b (memory st m) a len := by
  refine ⟨?_,h.lo,h.hi,h.cpu st,h.mark st,h.key st⟩
  rw [← h.size]
  exact stackRead st m Name.lengthPA 0x3e08 (by decide +kernel) (by decide +kernel)

theorem Child.initializeKey (h : Child b m st pa dt j a len) :
    Child b m (write st 0x3d20 8 regName) pa dt j a len := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,h.nz,h.lo,h.hi,h.cpu,h.mark,h.key⟩
  all_goals rw [Node.read_other _ _ _ _ (by decide)]
  · exact h.tree
  · exact h.slice.ptr
  · exact h.slice.len
  · exact h.ptr
  exact h.size

theorem NodeInfo.more (info : NodeInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (tr : Traversal b (memory st m)) (child : Child b m st pa dt j a len) :
    ∃ k t s, program.run b.ram backPC (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b (i+1) m t s st := by
  obtain ⟨head,live⟩ := nextChild p h child.node
  rw [loopDest,ite_eq_right (fun e => child.nz (beq_iff_eq.mp e))] at head
  obtain ⟨_,t,s,run,post⟩ := info.iteration p live rfl child.tag tr child.toChildData
  exact ⟨_,t,s,first head run,post⟩

theorem NodeInfo.first (info : NodeInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (stack : r.get 2 = sp)
    (gp : bootGP r) (held : Held b (memory st m)) (child : Child b m st pa dt j a len) :
    ∃ k t s, program.run b.ram firstPC (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b 1 m t s st := by
  have work : Work (memory st m) := StackHead.work ⟨st,m,rfl⟩
  obtain ⟨head,live,ptr,tr⟩ := firstChild p stack gp held work child.node child.nz
  have eq : put regPA 8 regName (memory st m) = memory (write st 0x3d20 8 regName) m := by
    have hit : (Span.mk initStackPA initStackSize st).covers regPA 8 = true := by
      change (Span.mk initStackPA initStackSize (fun _ => 0)).covers regPA 8 = true
      decide +kernel
    rw [memory,put,ite_eq_left hit]
    simp only [Span.set,Span.offset,show regPA.toNat - initStackPA.toNat = 0x3d20 by decide +kernel,memory]
  rw [eq] at head tr
  have init := child.initializeKey
  obtain ⟨_,t,s,run,post⟩ := info.iteration p live ptr init.tag tr init.toChildData
  exact ⟨_,t,s,transfer head run,post.prepend (Iterator.Kept.key st)⟩

/-- The no-child discriminant and the accumulated count suffice for
the whole epilogue, AP setup and handoff to frame metadata. -/
theorem endOfChildren (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (h : Live r b.harts) (held : Held b (memory st m)) (done : read st 0x3e00 8 = 0) :
    ∃ out, program.run b.ram backPC (frame r st m) (2 + (blocks b + 1) + 1) =
      some (KA.frameMeta,out) ∧ AtMeta b (memory st m) out ∧
      Metadata.Source b out.mem ∧ Fixed b out.mem := by
  have empty := stackRead st m childPA 0x3e00 (by decide +kernel) (by decide +kernel)
  rw [done] at empty
  exact exhausted p bound h held empty

end M0.Runtime.Allocation.Processors
