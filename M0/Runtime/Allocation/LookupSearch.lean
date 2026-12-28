import M0.Runtime.Allocation.LookupCompare
import M0.Runtime.Allocation.LookupNext
import M0.Runtime.Allocation.LookupCopy
import M0.DeviceTree.Node.CpuSource

/-! Search through a sequence of properties. In this DTB every
preceding key differs in length from the requested key. Equal lengths
at the last item still require equality of every key byte. -/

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

inductive Search (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File)
    (q n : PAddr) (target : Nat) (key : Fdt.Name) : Nat → Prop where
  | hit (field : Field b m pa dt target key) (len : n = Ascii.idx key.length)
      (positive : 0 < key.length)
      (equal : ∀ st, Equal b (Node.Cpus.memory st m) (keyVA pa dt (keyOff dt target)) q key.length) :
      Search b m pa dt q n target key target
  | miss {j : Nat} {other : Fdt.Name} (field : Field b m pa dt j other)
      (len : Node.Name.index other.length ≠ n)
      (rest : Search b m pa dt q n target key (afterItem dt j)) :
      Search b m pa dt q n target key j

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {b : BootConfig} {u : RegMap} {s : Bytes} {key : Fdt.Name} {target : Nat}

theorem Search.nonzero (h : Search b m pa dt q n target key j) (reader : Reader b.ram m pa dt) :
    Node.Property.available dt j ≠ 0 := by
  have fits : afterItem dt j ≤ Fdt.word dt 36 := by
    cases h with
    | hit field _ _ _ => exact field.item.fits
    | miss field _ _ => exact field.item.fits
  unfold afterItem at fits
  intro eq
  have bad := congrArg BitVec.toNat eq
  rw [available_eq reader] at bad
  change Fdt.word dt 36 - j = 0 at bad
  omega

theorem examine (c : Runtime.Stack.Context) (reader : Reader c.bank m pa dt)
    (l : Layout off out) (h : Regs r u off) (data : StackData r st s off)
    (cursor : Slice s off pa dt j) (len : u.get 10 = Node.Property.available dt j)
    (field : Field b m pa dt j key) (bank : c.bank = b.ram) :
    ∃ blocks v t, program.run c.bank loopPC (frame u s m) blocks =
      some (dest r (Node.Name.index key.length),frame v t m) ∧
      Regs r v off ∧ StackData r st t off ∧ Slice t off pa dt (afterItem dt j) ∧
      Parsed t (off+80) pa dt j key ∧ v.get 19 = keyVA pa dt (keyOff dt j) := by
  obtain ⟨k,v,t,head,regs,data',cur,fields⟩ := step c reader l h data cursor len field.item
    (by rw [bank]; exact field.ascii)
  obtain ⟨w,last,post,ok⟩ := gate c l regs m fields field.nonzero
  exact ⟨_,w,t,Program.chain head last,post,data',cur,fields,ok⟩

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
  induction search generalizing u s with
  | hit field size pos equal =>
    obtain ⟨_,v,t,head,regs,data',_,fields,name⟩ := examine c reader l h data cursor len field rfl
    have same : Node.Name.index key.length = r.get 13 := size.symm
    rw [dest,ite_eq_right (fun ne => ne same)] at head
    have bytes : Equal b (Node.Cpus.memory t m) (v.get 19) (r.get 12) key.length := by
      rw [name]
      exact equal t
    obtain ⟨w,cmp,regs',ptr⟩ := matchName regs size field.ascii.small pos bytes
    obtain ⟨q,t',last,post⟩ := finish c l regs' dst m top even data' fields (ptr.trans name) size
    exact ⟨_,q,t',Program.chain head (Program.chain cmp last),post⟩
  | miss field neq rest ih =>
    obtain ⟨_,v,t,head,regs,data',cur,_,_⟩ := examine c reader l h data cursor len field rfl
    rw [dest,ite_eq_left neq] at head
    obtain ⟨back,regs'⟩ := skip c l regs t m cur.len (rest.nonzero reader) data'.flag
    obtain ⟨_,q,t',last,post⟩ := ih regs' data' cur rfl
    exact ⟨_,q,t',Program.chain head (Program.chain back last),post⟩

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
