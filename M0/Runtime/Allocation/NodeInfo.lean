import M0.Runtime.Allocation.Iterator
import M0.Runtime.Allocation.LookupAbsent

/-! Four property searches on one CPU node. The premises describe
only bytes, structure-block items and keys. No dynamic register or
memory state after a call appears in the input. -/

namespace M0.Runtime.Allocation.Processors
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Node M0.Runtime.Replay M0.Runtime.Report

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

open Node.Property

inductive StatusInfo (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) : Prop where
  | present {status : PAddr} {n size : Nat}
      (req : Lookup.Request b m pa dt j Usable.statusKey 6 status size)
      (ptr : status ≠ 0) (text : AsStr.Value b.ram m status size n)
      (value : Usable.Status b.ram m status n true) : StatusInfo b m pa dt j
  | missing (absent : Lookup.Absent b m pa dt j Usable.statusKey 6) : StatusInfo b m pa dt j

inductive MmuInfo (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) : Bool → Prop where
  | present {value : PAddr} {n size : Nat} {enabled : Bool}
      (req : Lookup.Request b m pa dt j Usable.mmuKey 8 value size)
      (ptr : value ≠ 0) (text : AsStr.Value b.ram m value size n)
      (mode : Usable.Mode b m value n enabled) : MmuInfo b m pa dt j enabled
  | missing (absent : Lookup.Absent b m pa dt j Usable.mmuKey 8) : MmuInfo b m pa dt j false

structure DeviceType (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) where
  kind : PAddr
  kindBytes : Nat
  typeReq : Lookup.Request b m pa dt j device 11 kind kindBytes
  present : kind ≠ 0
  type : AsStr.Value b.ram m kind kindBytes 3
  cpu : ∀ st, Cpu b (Cpus.memory st m) kind
  key : ∀ st, Cpu b (Cpus.memory st m) Processors.key

structure NodeInfo (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) where
  reader : Reader b.ram m pa dt
  status : StatusInfo b m pa dt j
  mmu : MmuInfo b m pa dt j true
  typed : DeviceType b m pa dt j
  reg : PAddr
  regBytes : Nat
  width : regBytes = 4 ∨ regBytes = 8
  regReq : Lookup.Request b m pa dt j regName 3 reg regBytes
  id : ∀ st k, k < regBytes → ∃ x, Byte b (Cpus.memory st m) (reg+Ascii.idx k) x

variable {b : BootConfig} {r : RegMap} {st : Bytes} {m : Memory} {a : PAddr} {i : Nat}

variable {pa : PAddr} {dt : File} {j : Nat}

theorem StatusInfo.query (status : StatusInfo b m pa dt j) (reader : Reader b.ram m pa dt)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Usable.Saved b r st m i)
    (arg : Query r Usable.localSP Usable.localSP Usable.statusKey 6 Usable.statusRet)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.cpuProperty,frame t s m) ∧
      Usable.Saved b t s m i ∧ Query t Usable.localSP Usable.localSP Usable.mmuKey 8 Usable.mmuRet ∧
      Lookup.Source s pa dt j ∧ Iterator.Kept st s := by
  cases status with
  | present req ptr text value =>
    obtain ⟨_,u,st',left,post,found,source,safe⟩ :=
      Lookup.lookup p reader Lookup.localLayout arg src req
    obtain ⟨_,v,s,right,held,call,keep⟩ :=
      Usable.statusOkay p (Lookup.preserved h post safe) found text ptr value
    exact ⟨_,v,s,transfer left right,held,call,
      source.keep (fun k lo _ => keep _ (Nat.le_trans (by decide +kernel) lo)),
      (Iterator.Kept.outside safe).trans (Iterator.Kept.stack keep)⟩
  | missing miss =>
    obtain ⟨_,u,s,left,post,none,source,safe⟩ :=
      Lookup.absent p reader Lookup.localLayout arg src miss
    obtain ⟨branch,live⟩ :=
      Usable.statusName p (Lookup.preserved h post safe) true (beq_iff_eq.mpr none)
    obtain ⟨right,held,call⟩ := Usable.query live
    exact ⟨_,_,s,transfer left (transfer branch right),held,call,source,Iterator.Kept.outside safe⟩

theorem MmuInfo.filter {enabled : Bool} (info : MmuInfo b m pa dt j enabled)
    (reader : Reader b.ram m pa dt) (status : StatusInfo b m pa dt j)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Usable.Saved b r st m i)
    (arg : Query r Usable.localSP Usable.localSP Usable.statusKey 6 Usable.statusRet)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (Pack.ret,frame t s m) ∧
      Live t i ∧ t.get 10 = Usable.decision enabled ∧
      Traversal b (Cpus.memory s m) ∧ Lookup.Source s pa dt j ∧ Iterator.Kept st s := by
  obtain ⟨_,_,_,head,ok,query,atMmu,kept⟩ := status.query reader p h arg src
  cases info with
  | present req ptr text mode =>
    obtain ⟨_,u,st',left,post,found,source,safe⟩ :=
      Lookup.lookup p reader Lookup.localLayout query atMmu req
    obtain ⟨_,v,s,right,live,answer,tr,keep⟩ :=
      Usable.mmu p (Lookup.preserved ok post safe) found text ptr mode
    exact ⟨_,v,s,transfer head (transfer left right),live,answer,tr,
      source.keep (fun k lo _ => keep _ (Nat.le_trans (by decide +kernel) lo)),
      kept.trans ((Iterator.Kept.outside safe).trans (Iterator.Kept.stack keep))⟩
  | missing absent =>
    obtain ⟨_,_,s,left,post,none,source,safe⟩ :=
      Lookup.absent p reader Lookup.localLayout query atMmu absent
    have held := Lookup.preserved ok post safe
    obtain ⟨v,right,live,zero⟩ := Usable.noMmu p held none
    exact ⟨_,v,s,transfer head (transfer left right),live,zero,held.data,source,
      kept.trans (Iterator.Kept.outside safe)⟩

theorem Lookup.Source.spilled (source : Lookup.Source st pa dt j) (r : RegMap) :
    Lookup.Source (Usable.spilled r st) pa dt j := by
  apply source.keep
  intro k lo _
  have bound : 0x3d20 ≤ Lookup.desc := by decide +kernel
  rw [Usable.spilled,write,ite_eq_right (by omega),write,ite_eq_right (by omega)]

/-- The extension loop includes a usable CPU even when the subsequent
processor-count loop skips it for missing type or ID information. -/
theorem MmuInfo.toDevice (mode : MmuInfo b m pa dt j true)
    (reader : Reader b.ram m pa dt) (status : StatusInfo b m pa dt j)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Usable.Saved b r st m i)
    (arg : Query r Usable.localSP Usable.localSP Usable.statusKey 6 Usable.statusRet)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.cpuProperty,frame t s m) ∧
      Live t i ∧ Query t sp Device.slot device 11 Device.ret ∧
      Traversal b (Cpus.memory s m) ∧ Lookup.Source s pa dt j ∧ Iterator.Kept st s := by
  obtain ⟨_,_,_,a,ok,yes,tr,src',kept⟩ := mode.filter reader status p h arg src
  obtain ⟨d,live,q⟩ := Device.enter ok yes b.ram (Cpus.memory _ m)
  exact ⟨_,_,_,transfer a d,live,q,tr,src',kept⟩

theorem DeviceType.query (info : DeviceType b m pa dt j) (reader : Reader b.ram m pa dt)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (arg : Query r sp Device.slot device 11 Device.ret)
    (tr : Traversal b (Cpus.memory st m)) (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.cpuProperty,frame t s m) ∧
      Live t i ∧ Query t sp Cell.ptr regName 3 Cell.startPC ∧
      Traversal b (Cpus.memory s m) ∧ Lookup.Source s pa dt j ∧ Iterator.Kept st s := by
  obtain ⟨_,u,st',left,post,found,source,safe⟩ :=
    Lookup.lookup p reader Lookup.deviceLayout arg src info.typeReq
  have tr' := Lookup.traversal tr safe (by decide) (by decide)
  obtain ⟨_,v,s,right,live,call,held,keep⟩ :=
    Device.run p (Lookup.live h post) tr' found info.type info.present info.cpu info.key
  exact ⟨_,v,s,transfer left right,live,call,held,
    source.keep (fun k lo _ => keep _ (Nat.le_trans (by decide +kernel) lo)),
    (Iterator.Kept.outside safe).trans (Iterator.Kept.stack keep)⟩

theorem NodeInfo.regOK (info : NodeInfo b m pa dt j)
    {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (arg : Query r sp Cell.ptr regName 3 Cell.startPC)
    (tr : Traversal b (Cpus.memory st m)) (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.cpuProperty (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b (i+1) m t s st := by
  obtain ⟨_,u,s,left,post,found,_,safe⟩ := Lookup.lookup p info.reader Lookup.regLayout arg src info.regReq
  obtain ⟨v,right,live,ra,dst,buf⟩ := Cell.run p (Lookup.live h post) (Lookup.regData found info.width (info.id s))
  exact ⟨_,v,s,transfer left right,live,ra,dst,buf,Lookup.traversal tr safe (by decide) (by decide),
    Iterator.Kept.outside safe⟩

theorem NodeInfo.accept (info : NodeInfo b m pa dt j) {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i)
    (tr : Traversal b (Cpus.memory st m)) (arg : r.get 10 = Pack.ptr) (ra : r.get 1 = Pack.ret)
    (src : Lookup.Source st pa dt j) :
    ∃ k t s, program.run b.ram KA.usableHarts (frame r st m) k = some (KA.fdtChild,frame t s m) ∧
      AtNext b (i+1) m t s st := by
  obtain ⟨head,saved,query⟩ := Usable.enter p h tr arg ra
  obtain ⟨_,_,_,a,h₂,q₂,t₂,s₂,k₂⟩ :=
    info.mmu.toDevice info.reader info.status p saved query (src.spilled r)
  obtain ⟨_,_,_,e,h₃,q₃,t₃,s₃,k₃⟩ := info.typed.query info.reader p h₂ q₂ t₂ s₂
  obtain ⟨_,v,s,f,post⟩ := info.regOK p h₃ q₃ t₃ s₃
  exact ⟨_,v,s,transfer head (transfer a (transfer e f)),
    post.prepend (((Iterator.Kept.spilled r st).trans k₂).trans k₃)⟩

end M0.Runtime.Allocation.Processors
