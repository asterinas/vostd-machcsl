import M0.Runtime.Allocation.LookupState

/-! A missing CPU property is reported by a null name pointer.
The same prefix proof as a successful lookup leads to either a child
node or the end of the current node. A failed comparison or a malformed
descriptor never serves as an absence proof. -/
namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def missingPC := rv_pc% KA.cpuProperty [81]

def Absent (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) (q n : PAddr) : Prop :=
  ∃ target, Before b m pa dt q n target j ∧ target + 4 ≤ Fdt.word dt 36 ∧
    (token dt target = 1 ∨ token dt target = 2)

variable {r u : RegMap} {st s : Bytes} {m : Memory} {off out j : Nat}
  {pa q n ret : PAddr} {dt : File} {b : BootConfig}

theorem endTag (initial : Bool) (c : Runtime.Stack.Context) (reader : Reader c.bank m pa dt)
    (l : Layout off out) (h : Regs r u off) (cur : Slice s off pa dt j)
    (len : u.get 10 = Node.Property.available dt j) (room : j + 4 ≤ Fdt.word dt 36)
    (stop : token dt j = 1 ∨ token dt j = 2) :
    ∃ k v, program.run c.bank (cursorPC initial)
        (frame (cursorRegs u (Node.Property.address pa dt j) initial) s m) k = some (missingPC,frame v s m) ∧
      Regs r v off := by
  have data := reader.tag room (Eq.refl (token dt j)) (by omega) s
  obtain ⟨_,dec⟩ := decode c l h cur.ptr (by rw [len,available_eq reader]; omega)
    data (by omega) initial
  rw [tagPC,ite_eq_right (by omega)] at dec
  let v := tagged u (Node.Property.address pa dt j) (token dt j)
  have cond : bcond .BNE (v.get 12) (v.get 24) = true := by
    change bcond .BNE (tagValue (token dt j)) (u.get 24) = true
    rw [h.prop]
    rcases stop with one | two
    · rw [one]; decide +kernel
    rw [two]; decide +kernel
  have test : program.run c.bank checkPC (frame v s m) 1 = some (missingPC,frame v s m) := by
    rw [one Blocks.cpuProperty_at59]
    simp only [sites,Blocks.cpuProperty_at59,basic,Option.getD_some]
    rw [Runtime.Stack.branch .BNE 12 24 0x3c true missingPC cond]
    rfl
  exact ⟨_,v,Program.chain dec test,h.tagged _ _⟩

theorem notFound (c : Runtime.Stack.Context) (l : Layout off out) (h : Regs r u off)
    (dest : r.get 10 = addr out) (m : Memory) (top : r.get 2 = addr (off+192))
    (even : (r.get 1).toNat % 2 = 0) (data : StackData r st s off) :
    ∃ v t, program.run c.bank missingPC (frame u s m) 2 = some (r.get 1,frame v t m) ∧
      Returned r v ∧ read t out 8 = 0 ∧ Outside st t off out := by
  have hi : 0x3ee8 ≤ Runtime.Stack.size := by decide +kernel
  have fits := l.fits
  have writeNone : program.run c.bank missingPC (frame u s m) 1 =
      some (popPC,frame u (write s out 8 0) m) := by
    rw [one Blocks.cpuProperty_at81]
    simp only [sites,Blocks.cpuProperty_at81,basic,Option.getD_some]
    rw [Ascii.saveAt c 8 0 out 0 popPC (h.out.trans dest) l.target (by omega)]
    rfl
  have slots : Slots r (write s out 8 0) off := by
    have := l.slot
    exact data.toSlots.keep fun _ _ _ => by rw [write,ite_eq_right (by omega)]
  obtain ⟨back,regs⟩ := pop c l h m slots top even
  refine ⟨_,_,Program.chain writeNone back,regs,?_,?_⟩
  · rw [Node.read_write]
  intro i hi away
  rw [write,ite_eq_right (by omega)]
  exact data.stable i hi

theorem absent {allowHigh : Bool} (p : Plan b allowHigh) (reader : Reader b.ram m pa dt)
    (l : Layout off out) (h : Query r (addr (off+192)) (addr out) q n ret)
    (source : Source st pa dt j) (miss : Absent b m pa dt j q n)
    (even : ret.toNat % 2 = 0 := by decide +kernel) :
    ∃ blocks v t, program.run b.ram KA.cpuProperty (frame r st m) blocks =
        some (ret,frame v t m) ∧ Returned r v ∧ read t out 8 = 0 ∧
      Source t pa dt j ∧ Outside st t off out := by
  obtain ⟨target,pre,room,stop⟩ := miss
  let c := (Node.Cpus.context p).window
  obtain ⟨u,s,head,regs,data,cur,len⟩ :=
    start (desc := desc) ⟨by decide,by decide,by decide +kernel⟩ c l m h.sp h.ptr
      source.tree source.slice (pre.nonzero reader room)
  rw [← h.key,← h.len] at pre
  obtain ⟨_,v,t,final,path,live,state,found,left⟩ := pre.run true p reader l regs data cur len room
  obtain ⟨_,w,test,ok⟩ := endTag final c reader l live found left room stop
  obtain ⟨_,_,done,post,none,safe⟩ :=
    notFound c l ok h.dst m h.sp (by rw [h.ra]; exact even) state
  rw [h.ra] at done
  exact ⟨_,_,_,Program.chain head (Program.chain path (Program.chain test done)),
    post,none,source.outside l safe,safe⟩

end M0.Runtime.Allocation.Processors.Lookup
