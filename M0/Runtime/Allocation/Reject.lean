import M0.Runtime.Allocation.Ignored

/-! A status rejection skips the MMU read. An MMU rejection skips the type
and ID reads. Later rejections affect only the count, preserving the ISA scan. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

open Node.Property Node.Cpus

inductive FailInfo (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) where
  | status (reader : Reader b.ram m pa dt) {a : PAddr} {n size : Nat}
      (req : Lookup.Request b m pa dt j Usable.statusKey 6 a size)
      (present : a ≠ 0) (text : AsStr.Value b.ram m a size n) (fail : Usable.Status b.ram m a n false)
  | mmu (reader : Reader b.ram m pa dt) (accepted : StatusInfo b m pa dt j)
      (mode : MmuInfo b m pa dt j false)
  | ignored (reader : Reader b.ram m pa dt) (accepted : StatusInfo b m pa dt j)
      (mode : MmuInfo b m pa dt j true) (reason : Ignored b m pa dt j)

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

variable {pa len : PAddr} {dt : File} {j : Nat}

theorem Usable.statusFail {n size : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (h : Usable.Saved b r st m i) (data : Found st 0x3cf0 a size)
    (val : AsStr.Value b.ram m a size n) (nz : a ≠ 0) (bad : Usable.Status b.ram m a n false) :
    ∃ k t s, program.run b.ram Usable.statusRet (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  obtain ⟨_,_,s,left,live,ptr,len,keep⟩ := readStatus p h data val
  obtain ⟨_,_,back,resumed,no⟩ := rejectStatus p live ptr nz len bad
  obtain ⟨skip,result⟩ := skipUnusable resumed no live.data
  exact ⟨_,_,s,transfer left (transfer back skip),result.prepend (fun j lo _ => keep j (by omega))⟩

theorem FailInfo.reject (info : FailInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (tr : Traversal b (memory st m)) (arg : r.get 10 = Pack.ptr) (ra : r.get 1 = Pack.ret)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.usableHarts (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  obtain ⟨head,saved,query⟩ := Usable.enter p h tr arg ra
  cases info with
  | status reader req present text fail =>
    obtain ⟨_,_,_,lookup,post,found,_,safe⟩ :=
      Lookup.lookup p reader Lookup.localLayout query (src.spilled r) req
    obtain ⟨_,t,s,run,final⟩ := Usable.statusFail p (Lookup.preserved saved post safe)
      found text present fail
    exact ⟨_,t,s,transfer head (transfer lookup run),
      final.prepend ((Iterator.Kept.spilled r st).trans (Iterator.Kept.outside safe))⟩
  | mmu reader accepted mode =>
    obtain ⟨_,_,s,queries,live,no,held,_,kept⟩ :=
      mode.filter reader accepted p saved query (src.spilled r)
    obtain ⟨skip,final⟩ := Usable.skipUnusable live no held
    exact ⟨_,_,s,transfer head (transfer queries skip),
      final.prepend ((Iterator.Kept.spilled r st).trans kept)⟩
  | ignored reader accepted mode reason =>
    obtain ⟨_,_,_,queries,live,q,tr,source,kept⟩ :=
      mode.toDevice reader accepted p saved query (src.spilled r)
    obtain ⟨_,t,s,skip,final⟩ := reason.run reader p live q tr source
    exact ⟨_,t,s,transfer head (transfer queries skip),
      final.prepend ((Iterator.Kept.spilled r st).trans kept)⟩

theorem FailInfo.iteration (info : FailInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh)
    (h : Live r i) (ptr : r.get 20 = a) (tag : Pack.Recognized b (memory st m) a len)
    (tr : Traversal b (memory st m)) (src : ChildData st pa dt j) :
    ∃ k t s, program.run b.ram nodePC (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  obtain ⟨_,⟨u,mem⟩,left,post⟩ := Pack.toUsable p h ptr tag tr
  obtain ⟨t,eq⟩ := post.rest st m rfl
  change mem = memory t m at eq
  subst mem
  obtain ⟨_,v,s,right,final⟩ := info.reject p post.live post.held post.arg post.link (src.packed post.packed)
  exact ⟨_,v,s,transfer left right,final.prepend (Iterator.Kept.pack post.writes)⟩

theorem FailInfo.more (info : FailInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (tr : Traversal b (memory st m)) (child : Child b m st pa dt j a len) :
    ∃ k t s, program.run b.ram backPC (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  obtain ⟨head,live⟩ := nextChild p h child.node
  rw [loopDest,ite_eq_right (fun e => child.nz (beq_iff_eq.mp e))] at head
  obtain ⟨_,t,s,run,post⟩ := info.iteration p live rfl child.tag tr child.toChildData
  exact ⟨_,t,s,first head run,post⟩

theorem FailInfo.first (info : FailInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (stack : r.get 2 = sp)
    (gp : bootGP r) (held : Held b (memory st m)) (child : Child b m st pa dt j a len) :
    ∃ k t s, program.run b.ram firstPC (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b 0 m t s st := by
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

end M0.Runtime.Allocation.Processors
