import M0.Runtime.Allocation.LookupCompare
import M0.Runtime.Allocation.LookupNext
import M0.Runtime.Allocation.LookupCopy
import M0.Runtime.Allocation.LookupNop
import M0.DeviceTree.Node.CpuSource

/-! Traverse properties by key. Same-width candidates must execute
the linked memcmp before the lookup may advance to the next property. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

structure Field (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat)
    (key : Fdt.Name) : Prop where
  item : Item dt j key
  ascii : Ascii.Text b.ram m (keyVA pa dt (keyOff dt j)) key.length
  nonzero : keyVA pa dt (keyOff dt j) ≠ 0

def Different (b : BootConfig) (m : Memory) (a q : PAddr) (n : Nat) : Prop :=
  ∃ steps z, Compare.Scan b m a q n steps z ∧ Compare.narrowed z ≠ 0

def Miss (b : BootConfig) (m : Memory) (a q n : PAddr) (name : Fdt.Name) : Prop :=
  Node.Name.index name.length ≠ n ∨
    (Node.Name.index name.length = n ∧ ∀ st, Different b (Node.Cpus.memory st m) a q name.length)

/-- A verified prefix of nonmatching property names. Both successful and
unsuccessful lookups traverse it with the same cursor and live registers. -/
inductive Before (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File)
    (q n : PAddr) (target : Nat) : Nat → Prop where
  | here : Before b m pa dt q n target target
  | nop {j : Nat} (room : j+8 ≤ Fdt.word dt 36) (tag : token dt j = 4)
      (rest : Before b m pa dt q n target (j+4)) :
      Before b m pa dt q n target j
  | skip {j : Nat} {other : Fdt.Name} (field : Field b m pa dt j other)
      (miss : Miss b m (keyVA pa dt (keyOff dt j)) q n other)
      (rest : Before b m pa dt q n target (afterItem dt j)) :
      Before b m pa dt q n target j

structure Search (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File)
    (q n : PAddr) (target : Nat) (key : Fdt.Name) (j : Nat) : Prop where
  prefixOK : Before b m pa dt q n target j
  field : Field b m pa dt target key
  len : n = Ascii.idx key.length
  positive : 0 < key.length
  equal : ∀ st, Equal b (Node.Cpus.memory st m) (keyVA pa dt (keyOff dt target)) q key.length

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}
variable {b : BootConfig} {u : RegMap} {s : Bytes} {key : Fdt.Name} {target : Nat}

theorem Search.hit (field : Field b m pa dt target key) (len : n = Ascii.idx key.length)
    (positive : 0 < key.length)
    (equal : ∀ st, Equal b (Node.Cpus.memory st m) (keyVA pa dt (keyOff dt target)) q key.length) :
    Search b m pa dt q n target key target := ⟨.here,field,len,positive,equal⟩

theorem Search.miss {other : Fdt.Name} (field : Field b m pa dt j other)
    (miss : Miss b m (keyVA pa dt (keyOff dt j)) q n other)
    (rest : Search b m pa dt q n target key (afterItem dt j)) :
    Search b m pa dt q n target key j :=
  ⟨.skip field miss rest.prefixOK,rest.field,rest.len,rest.positive,rest.equal⟩

theorem Search.nop (room : j+8 ≤ Fdt.word dt 36) (tag : token dt j = 4)
    (rest : Search b m pa dt q n target key (j+4)) :
    Search b m pa dt q n target key j :=
  ⟨.nop room tag rest.prefixOK,rest.field,rest.len,rest.positive,rest.equal⟩

theorem Before.nonzero (h : Before b m pa dt q n target j) (reader : Reader b.ram m pa dt)
    (last : target + 4 ≤ Fdt.word dt 36) : Node.Property.available dt j ≠ 0 := by
  have fits : j + 4 ≤ Fdt.word dt 36 := by
    cases h with
    | here => exact last
    | nop room _ _ => omega
    | skip field _ _ =>
      have := field.item.fits
      unfold afterItem at this
      omega
  intro eq
  have bad := congrArg BitVec.toNat eq
  rw [available_eq reader] at bad
  change Fdt.word dt 36 - j = 0 at bad
  omega

theorem Search.room (h : Search b m pa dt q n target key j) :
    target + 4 ≤ Fdt.word dt 36 := by
  have := h.field.item.fits
  unfold afterItem at this
  omega

theorem Search.nonzero (h : Search b m pa dt q n target key j) (reader : Reader b.ram m pa dt) :
    Node.Property.available dt j ≠ 0 := h.prefixOK.nonzero reader h.room

theorem examine (initial : Bool) (c : Runtime.Stack.Context) (reader : Reader c.bank m pa dt)
    (l : Layout off out) (h : Regs r u off) (data : StackData r st s off)
    (cursor : Slice s off pa dt j) (len : u.get 10 = Node.Property.available dt j)
    (field : Field b m pa dt j key) (bank : c.bank = b.ram) :
    ∃ blocks v t, program.run c.bank (cursorPC initial)
        (frame (cursorRegs u (Node.Property.address pa dt j) initial) s m) blocks =
      some (dest r (Node.Name.index key.length),frame v t m) ∧
      Regs r v off ∧ StackData r st t off ∧ Slice t off pa dt (afterItem dt j) ∧
      Parsed t (off+80) pa dt j key ∧ v.get 19 = keyVA pa dt (keyOff dt j) := by
  obtain ⟨k,v,t,head,regs,data',cur,fields⟩ := step initial c reader l h data cursor len field.item
    (by rw [bank]; exact field.ascii)
  obtain ⟨w,last,post,ok⟩ := gate c l regs m fields field.nonzero
  exact ⟨_,w,t,Program.chain head last,post,data',cur,fields,ok⟩

theorem skipName {other : Fdt.Name} (h : Regs r u off) (st : Bytes)
    (field : Field b m pa dt j other) (ptr : u.get 19 = keyVA pa dt (keyOff dt j))
    (miss : Miss b m (keyVA pa dt (keyOff dt j)) (r.get 12) (r.get 13) other) :
    ∃ k v, program.run b.ram (dest r (Node.Name.index other.length)) (frame u st m) k =
      some (skipPC,frame v st m) ∧ Regs r v off := by
  rcases miss with size | ⟨size,diff⟩
  · rw [dest,ite_eq_left size]
    exact ⟨0,u,rfl,h⟩
  rw [dest,ite_eq_right (fun ne => ne size)]
  obtain ⟨_,_,scan,bad⟩ := diff st
  rw [← ptr] at scan
  obtain ⟨v,run,live,_⟩ := compareName h size.symm field.ascii.small scan
  rw [selected,ite_eq_right bad] at run
  exact ⟨_,v,run,live⟩

theorem Before.run (initial : Bool) {allowHigh : Bool} (plan : Plan b allowHigh) (reader : Reader b.ram m pa dt)
    (l : Layout off out) (h : Regs r u off) (data : StackData r st s off)
    (cursor : Slice s off pa dt j) (len : u.get 10 = Node.Property.available dt j)
    (pre : Before b m pa dt (r.get 12) (r.get 13) target j) (last : target + 4 ≤ Fdt.word dt 36) :
    ∃ blocks v t final, program.run b.ram (cursorPC initial)
        (frame (cursorRegs u (Node.Property.address pa dt j) initial) s m) blocks =
      some (cursorPC final,frame (cursorRegs v (Node.Property.address pa dt target) final) t m) ∧
      Regs r v off ∧ StackData r st t off ∧ Slice t off pa dt target ∧
      v.get 10 = Node.Property.available dt target := by
  let c := (Node.Cpus.context plan).window
  induction pre generalizing initial u s with
  | here => exact ⟨0,u,s,initial,rfl,h,data,cursor,len⟩
  | nop room tag rest ih =>
    obtain ⟨_,v,t,first,regs,data',cur,len'⟩ := advanceNop initial c reader l h data cursor len room tag
    obtain ⟨_,q,t',final,tail,post⟩ := ih false regs data' cur len'
    exact ⟨_,q,t',final,Program.chain first tail,post⟩
  | skip field miss rest ih =>
    obtain ⟨_,v,t,head,regs,data',cur,_,ptr⟩ := examine initial c reader l h data cursor len field rfl
    obtain ⟨_,w,cmp,kept⟩ := skipName regs t field ptr miss
    obtain ⟨back,regs'⟩ := Lookup.skip c l kept t m cur.len (rest.nonzero reader last) data'.flag
    obtain ⟨_,q,t',final,tail,post⟩ := ih true regs' data' cur rfl
    exact ⟨_,q,t',final,Program.chain head (Program.chain cmp (Program.chain back tail)),post⟩

def Done (bank : RamBank) (r : RegMap) (st : Bytes) (m : Memory) (off out : Nat)
    (pa : PAddr) (dt : File) (target : Nat) (key : Fdt.Name) (pc : PAddr) (u : RegMap) (s : Bytes) :=
  ∃ blocks v t, program.run bank pc (frame u s m) blocks = some (r.get 1,frame v t m) ∧
    Returned r v ∧ Parsed t out pa dt target key ∧ Outside st t off out

theorem loop {allowHigh : Bool} (plan : Plan b allowHigh) (reader : Reader b.ram m pa dt)
    (l : Layout off out) (h : Regs r u off) (data : StackData r st s off)
    (cursor : Slice s off pa dt j) (len : u.get 10 = Node.Property.available dt j)
    (dst : r.get 10 = addr out) (top : r.get 2 = addr (off+192)) (even : (r.get 1).toNat % 2 = 0)
    (search : Search b m pa dt (r.get 12) (r.get 13) target key j) :
    Done b.ram r st m off out pa dt target key loopPC u s := by
  let c := (Node.Cpus.context plan).window
  obtain ⟨_,w,s',final,path,live,state,atKey,remaining⟩ :=
    search.prefixOK.run true plan reader l h data cursor len search.room
  obtain ⟨_,v,t,head,regs,data',_,fields,name⟩ :=
    examine final c reader l live state atKey remaining search.field rfl
  have same : Node.Name.index key.length = r.get 13 := search.len.symm
  rw [dest,ite_eq_right (fun ne => ne same)] at head
  have bytes : Equal b (Node.Cpus.memory t m) (v.get 19) (r.get 12) key.length := by
    rw [name]
    exact search.equal t
  obtain ⟨w,cmp,regs',ptr⟩ :=
    matchName regs search.len search.field.ascii.small bytes
  obtain ⟨q,t',last,post⟩ := finish c l regs' dst m top even data' fields (ptr.trans name) search.len
  exact ⟨_,q,t',Program.chain path (Program.chain head (Program.chain cmp last)),post⟩

theorem runAt {desc : Nat} (whereAt : Placement desc) {allowHigh : Bool} (plan : Plan b allowHigh) (reader : Reader b.ram m pa dt) (l : Layout off out)
    (owner : read st (desc+72) 8 = KA.deviceTree) (slice : Slice st (desc+80) pa dt j) (sp : r.get 2 = addr (off+192)) (arg : r.get 11 = addr desc)
    (dst : r.get 10 = addr out) (even : (r.get 1).toNat % 2 = 0)
    (search : Search b m pa dt (r.get 12) (r.get 13) target key j) :
    Done b.ram r st m off out pa dt target key KA.cpuProperty r st := by
  obtain ⟨u,t,head,regs,data,cur,len⟩ := start whereAt (Node.Cpus.context plan).window l m sp arg owner slice
    (search.nonzero reader)
  obtain ⟨_,q,t',last,post⟩ := loop plan reader l regs data cur len dst sp even search
  exact ⟨_,q,t',Program.chain head last,post⟩

theorem run {allowHigh : Bool} (plan : Plan b allowHigh) (reader : Reader b.ram m pa dt) (l : Layout off out)
    (source : Source st pa dt j) (sp : r.get 2 = addr (off+192)) (arg : r.get 11 = addr desc)
    (dst : r.get 10 = addr out) (even : (r.get 1).toNat % 2 = 0)
    (search : Search b m pa dt (r.get 12) (r.get 13) target key j) :
    Done b.ram r st m off out pa dt target key KA.cpuProperty r st :=
  runAt (desc := desc) ⟨by decide,by decide,by decide +kernel⟩ plan reader l source.tree
    source.slice sp arg dst even search

end M0.Runtime.Allocation.Processors.Lookup
