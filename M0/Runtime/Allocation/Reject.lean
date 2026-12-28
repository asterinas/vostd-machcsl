import M0.Runtime.Allocation.FailedStatus

/-! The disabled-child path. A five-byte status value containing
"fail" followed by a NUL causes the compiler's early return. The count
remains unchanged. No premise inspects the node's remaining properties. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

open Node.Property Node.Cpus

structure FailInfo (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) where
  reader : Reader b.ram m pa dt
  status : PAddr
  statusReq : Lookup.Request b m pa dt j Usable.statusKey 6 status 5
  present : status ≠ 0
  text : AsStr.Value b.ram m status 3
  fail : Usable.Fail b.ram m status

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

variable {pa len : PAddr} {dt : File} {j : Nat}

theorem Usable.statusFail {allowHigh : Bool} (p : Plan b allowHigh) (h : Usable.Saved b r st m i) (data : Found st 0x3cf0 a 5)
    (val : AsStr.Value b.ram m a 3) (nz : a ≠ 0) (bad : Usable.Fail b.ram m a) :
    ∃ k t s, program.run b.ram Usable.statusRet (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  obtain ⟨left,live,args⟩ := found p h data
  obtain ⟨_,_,s,str,post⟩ := AsStr.run (Cpus.context p) args val
  obtain ⟨test,valid⟩ := length (live.string post) (by rw [post.ptr]; exact nz) post.len
  obtain ⟨cmp,after⟩ := compareFail valid post.ptr bad
  obtain ⟨back,resumed⟩ := falseReturn p after
  obtain ⟨skip,result⟩ := skipUnusable resumed rfl after.data
  exact ⟨_,_,s,transfer left (transfer str (transfer test (transfer cmp (transfer back skip)))),
    result.prepend (fun j lo _ => post.kept j (Or.inr (by omega)))⟩

theorem FailInfo.reject (info : FailInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (tr : Traversal b (memory st m)) (arg : r.get 10 = Pack.ptr) (ra : r.get 1 = Pack.ret)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.usableHarts (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  obtain ⟨head,saved,query⟩ := Usable.enter p h tr arg ra
  have src' : Lookup.Source (Usable.spilled r st) pa dt j := by
    apply src.keep
    intro k lo _
    have bound : 0x3d20 ≤ Lookup.desc := by decide +kernel
    rw [Usable.spilled,write,ite_eq_right (by omega),write,ite_eq_right (by omega)]
  obtain ⟨_,_,_,lookup,post,found,_,safe⟩ :=
    Lookup.lookup p info.reader Lookup.localLayout query src' info.statusReq
  obtain ⟨_,t,s,run,final⟩ := Usable.statusFail p (Lookup.preserved saved post safe)
    found info.text info.present info.fail
  exact ⟨_,t,s,transfer head (transfer lookup run),
    final.prepend ((Iterator.Kept.spilled r st).trans (Iterator.Kept.outside safe))⟩

theorem FailInfo.iteration (info : FailInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh)
    (h : Live r i) (ptr : r.get 20 = a) (tag : Processors.Tag b (memory st m) a len)
    (tr : Traversal b (memory st m)) (src : ChildData st pa dt j) :
    ∃ k t s, program.run b.ram nodePC (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b i m t s st := by
  obtain ⟨⟨u,mem⟩,left,post⟩ := Pack.toUsable p h ptr tag tr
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
