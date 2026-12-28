import M0.Runtime.Allocation.Iterator

/-! Four property searches on one CPU node. The premises describe
only bytes, structure-block items and keys. No dynamic register or
memory state after a call appears in the input. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

open Node.Property

structure NodeInfo (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) where
  reader : Reader b.ram m pa dt
  status : PAddr
  mmu : PAddr
  kind : PAddr
  reg : PAddr
  statusReq : Lookup.Request b m pa dt j Usable.statusKey 6 status 5
  mmuReq : Lookup.Request b m pa dt j Usable.mmuKey 8 mmu 11
  typeReq : Lookup.Request b m pa dt j device 11 kind 4
  regReq : Lookup.Request b m pa dt j regName 3 reg 4
  present : status ≠ 0 ∧ mmu ≠ 0 ∧ kind ≠ 0
  text : AsStr.Value b.ram m status 3
  okay : Usable.Okay b.ram m status
  mode : AsStr.Value b.ram m mmu 9
  diff : ∀ st, Usable.Diff b (Cpus.memory st m) mmu Usable.noneKey 6
  type : AsStr.Value b.ram m kind 2
  cpu : ∀ st, Cpu b (Cpus.memory st m) kind
  key : ∀ st, Cpu b (Cpus.memory st m) Processors.key
  id : ∀ st k, k < 4 → ∃ x, Byte b (Cpus.memory st m) (reg+Ascii.idx k) x

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

variable {pa : PAddr} {dt : File} {j : Nat}

theorem NodeInfo.statusOK (info : NodeInfo b m pa dt j)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Usable.Saved b r st m i)
    (arg : Query r Usable.localSP Usable.localSP Usable.statusKey 6 Usable.statusRet)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.cpuProperty,frame t s m) ∧
      Usable.Saved b t s m i ∧ Query t Usable.localSP Usable.localSP Usable.mmuKey 8 Usable.mmuRet ∧
      Lookup.Source s pa dt j ∧ Iterator.Kept st s := by
  obtain ⟨_,u,st',left,post,found,source,safe⟩ :=
    Lookup.lookup p info.reader Lookup.localLayout arg src info.statusReq
  obtain ⟨_,v,s,right,held,call,keep⟩ :=
    Usable.statusOkay p (Lookup.preserved h post safe) found info.text info.present.1 info.okay
  exact ⟨_,v,s,transfer left right,held,call,
    source.keep (fun k lo _ => keep _ (Nat.le_trans (by decide +kernel) lo)),
    (Iterator.Kept.outside safe).trans (Iterator.Kept.stack keep)⟩

theorem NodeInfo.mmuOK (info : NodeInfo b m pa dt j)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Usable.Saved b r st m i)
    (arg : Query r Usable.localSP Usable.localSP Usable.mmuKey 8 Usable.mmuRet)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.cpuProperty,frame t s m) ∧
      Live t i ∧ Query t sp Device.slot device 11 Device.ret ∧
      Traversal b (Cpus.memory s m) ∧ Lookup.Source s pa dt j ∧ Iterator.Kept st s := by
  obtain ⟨_,u,st',left,post,found,source,safe⟩ :=
    Lookup.lookup p info.reader Lookup.localLayout arg src info.mmuReq
  obtain ⟨_,v,s,right,live,call,tr,keep⟩ :=
    Usable.mmu p (Lookup.preserved h post safe) found info.mode info.present.2.1 info.diff
  exact ⟨_,v,s,transfer left right,live,call,tr,
    source.keep (fun k lo _ => keep _ (Nat.le_trans (by decide +kernel) lo)),
    (Iterator.Kept.outside safe).trans (Iterator.Kept.stack keep)⟩

theorem NodeInfo.deviceOK (info : NodeInfo b m pa dt j)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (arg : Query r sp Device.slot device 11 Device.ret)
    (tr : Traversal b (Cpus.memory st m)) (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.cpuProperty,frame t s m) ∧
      Live t i ∧ Query t sp Cell.ptr regName 3 Cell.startPC ∧
      Traversal b (Cpus.memory s m) ∧ Lookup.Source s pa dt j ∧ Iterator.Kept st s := by
  obtain ⟨_,u,st',left,post,found,source,safe⟩ :=
    Lookup.lookup p info.reader Lookup.deviceLayout arg src info.typeReq
  have tr' := Lookup.traversal tr safe (by decide) (by decide)
  obtain ⟨_,v,s,right,live,call,held,keep⟩ :=
    Device.run p (Lookup.live h post) tr' found info.type info.present.2.2 info.cpu info.key
  exact ⟨_,v,s,transfer left right,live,call,held,
    source.keep (fun k lo _ => keep _ (Nat.le_trans (by decide +kernel) lo)),
    (Iterator.Kept.outside safe).trans (Iterator.Kept.stack keep)⟩

theorem NodeInfo.regOK (info : NodeInfo b m pa dt j)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (arg : Query r sp Cell.ptr regName 3 Cell.startPC)
    (tr : Traversal b (Cpus.memory st m)) (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b (i+1) m t s st := by
  obtain ⟨_,u,s,left,post,found,_,safe⟩ := Lookup.lookup p info.reader Lookup.regLayout arg src info.regReq
  obtain ⟨v,right,live,ra,dst,buf⟩ := Cell.run p (Lookup.live h post) (Lookup.regData found (info.id s))
  exact ⟨_,v,s,transfer left right,live,ra,dst,buf,Lookup.traversal tr safe (by decide) (by decide),
    Iterator.Kept.outside safe⟩

theorem NodeInfo.accept (info : NodeInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (tr : Traversal b (Cpus.memory st m)) (arg : r.get 10 = Pack.ptr) (ra : r.get 1 = Pack.ret)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.usableHarts (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b (i+1) m t s st := by
  obtain ⟨head,saved,query⟩ := Usable.enter p h tr arg ra
  have src' : Lookup.Source (Usable.spilled r st) pa dt j := by
    apply src.keep
    intro k lo _
    have bound : 0x3d20 ≤ Lookup.desc := by decide +kernel
    rw [Usable.spilled,write,ite_eq_right (by omega),write,ite_eq_right (by omega)]
  obtain ⟨_,_,_,a,h₁,q₁,s₁,k₁⟩ := info.statusOK p saved query src'
  obtain ⟨_,_,_,d,h₂,q₂,t₂,s₂,k₂⟩ := info.mmuOK p h₁ q₁ s₁
  obtain ⟨_,_,_,e,h₃,q₃,t₃,s₃,k₃⟩ := info.deviceOK p h₂ q₂ t₂ s₂
  obtain ⟨_,v,s,f,post⟩ := info.regOK p h₃ q₃ t₃ s₃
  exact ⟨_,v,s,transfer head (transfer a (transfer d (transfer e f))),
    post.prepend ((((Iterator.Kept.spilled r st).trans k₁).trans k₂).trans k₃)⟩

end M0.Runtime.Allocation.Processors
