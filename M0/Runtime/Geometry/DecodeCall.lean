import M0.Runtime.Geometry.DecodeBytes

/-! The two u64 reads of a 2-cell address and 2-cell size. The third
call takes the exhausted branch without touching the FDT bytes. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Decode
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions
open M0.Runtime.Geometry.BigEndian M0.Runtime.Allocation
open private M0.Runtime.Replay.Program.append_sites from M0.Runtime.Transport.Route

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

inductive Field where | address | size

def Field.len : Field → Addr | .address => 16 | .size => 8
def Field.link : Field → Addr | .address => entry + 0x120 | .size => entry + 0x144
def cursor := frameSP + 0x30e8
def pos := phys cursor
def remPA := pos+8

def lengthSites : List Site := rv_sites% KA.snapshot [KA.fdtU64,KA.fdtU64+0x8]
def pointerSites : List Site := rv_sites% KA.snapshot [KA.fdtU64+0x8,KA.fdtU64+0xa]
def commitSites : List Site := rv_sites% KA.snapshot [KA.fdtU64+0xac,KA.fdtU64+0xb4]
def endSites : List Site := rv_sites% KA.snapshot [KA.fdtU64+0xb4,KA.fdtU64+0xb8]

private theorem flat : program.flatten [KA.fdtU64,pc 8] =
    some (lengthSites ++ (pointerSites ++ (reads ++ (ops ++ commitSites)))) := by kernel_rfl

private theorem empty : program.flatten [KA.fdtU64,pc 0xb4] =
    some (lengthSites ++ endSites) := by kernel_rfl

def startRegs (r : RegMap) (f : Field) := (r.set 12 f.len).set 11 8
def pointed (r : RegMap) (f : Field) (ptr : PAddr) := (startRegs r f).set 13 ptr
def after (m : Memory) (ptr len : PAddr) := put remPA 8 len (put pos 8 ptr m)

structure Cursor (m : Memory) (ptr n : Addr) : Prop where
  address : Report.Word m pos 8 ptr
  len : Report.Word m remPA 8 n

variable {b : BootConfig} {r q : RegMap} {m : Memory} {ptr n : PAddr}

theorem Cursor.after (h : Cursor m ptr n) :
    Cursor (Decode.after m (ptr+8) (n-8)) (ptr+8) (n-8) :=
  ⟨other (same ⟨_,h.address⟩ _) (by decide +kernel) _,same ((Has.put ⟨_,h.len⟩ _ _ _)) _⟩

theorem effect (m : Memory) (ptr len : PAddr) : Writes m (after m ptr len) pos 16 :=
  ((Writes.store _ _ _ ptr).widen (by decide +kernel) (by decide +kernel)).trans
    ((Writes.store _ _ _ len).widen (by decide +kernel) (by decide +kernel))

private theorem length (p : Plan b allowHigh) (f : Field) (arg : r.get 10 = cursor)
    (len : Report.Word m remPA 8 f.len) :
    Early.run KA.fdtU64 ⟨r,m⟩ lengthSites b.ram = some (pc 8,⟨startRegs r f,m⟩) := by
  have ld := Allocation.load (r := r) (op := .ld) (d := 12) (rs := 10) (k := 8)
    (npc := pc 2) (pc := KA.fdtU64) (by rw [arg]; kernel_rfl) (by decide +kernel)
    (p.legal (cursor+8) 8) len (by decide)
  have h : Early.run KA.fdtU64 ⟨r,m⟩ lengthSites b.ram =
      (Act.run KA.fdtU64 (pc 2) ⟨r,m⟩ (.load .ld 12 10 8) b.ram).bind
        (fun x => Early.run x.1 x.2 lengthSites.tail b.ram) := by kernel_rfl
  rw [h,ld]
  cases f <;> rfl

private theorem pointer (p : Plan b allowHigh) (arg : r.get 10 = cursor)
    (addr : Report.Word m pos 8 ptr) :
    Early.run (pc 8) ⟨r,m⟩ pointerSites b.ram = some (pc 0xa,⟨r.set 13 ptr,m⟩) := by
  have ld := Allocation.load (r := r) (op := .ld) (d := 13) (rs := 10) (k := 0)
    (npc := pc 0xa) (pc := pc 8) (by rw [arg]; kernel_rfl) (by decide +kernel)
    (p.legal cursor 8) addr (by decide)
  have h : Early.run (pc 8) ⟨r,m⟩ pointerSites b.ram =
      (Act.run (pc 8) (pc 0xa) ⟨r,m⟩ (.load .ld 13 10 0) b.ram).bind
        (fun x => Early.run x.1 x.2 [] b.ram) := by kernel_rfl
  rw [h,ld]
  rfl

private theorem commit (p : Plan b allowHigh) (f : Field) (c : Cursor m ptr f.len)
    (arg : r.get 10 = cursor) (link : r.get 1 = f.link)
    (a : r.get 13 = ptr+8) (l : r.get 12 = f.len-8) :
    Early.run (pc 0xac) ⟨r,m⟩ commitSites b.ram =
      some (f.link,⟨r.set 10 1,after m (ptr+8) (f.len-8)⟩) := by
  have st := Allocation.store (r := r) (op := .sd) (rs := 10) (rt := 13) (k := 0)
    (npc := pc 0xae) (pc := pc 0xac) (a := pos) (by rw [arg]; kernel_rfl) (by decide +kernel)
    (p.legal cursor 8) ⟨_,c.address⟩
  have st' := Allocation.store (r := r) (op := .sd) (rs := 10) (rt := 12) (k := 8)
    (npc := pc 0xb0) (pc := pc 0xae) (a := remPA) (by rw [arg]; kernel_rfl) (by decide +kernel)
    (p.legal (cursor+8) 8) (Has.put ⟨_,c.len⟩ pos 8 (ptr+8))
  rw [a] at st
  rw [l] at st'
  have h : Early.run (pc 0xac) ⟨r,m⟩ commitSites b.ram =
      (Act.run (pc 0xac) (pc 0xae) ⟨r,m⟩ (.store .sd 10 13 0) b.ram).bind
        (fun x => Early.run x.1 x.2 commitSites.tail b.ram) := by kernel_rfl
  have h' (t : Memory) : Early.run (pc 0xae) ⟨r,t⟩ commitSites.tail b.ram =
      (Act.run (pc 0xae) (pc 0xb0) ⟨r,t⟩ (.store .sd 10 12 8) b.ram).bind
        (fun x => Early.run x.1 x.2 commitSites.tail.tail b.ram) := by kernel_rfl
  rw [h,st]
  dsimp only [Option.bind_some,Store.value,Store.width]
  rw [h',st']
  have ret (t : Memory) :
      Early.run (pc 0xb0) ⟨r.set 1 f.link,t⟩ commitSites.tail.tail b.ram =
        some (f.link,⟨(r.set 1 f.link).set 10 1,t⟩) := by cases f <;> rfl
  simp only [set_known _ _ _ link] at ret
  exact ret _

structure Done (r : RegMap) (m : Memory) (ptr : PAddr) (x : Eight) (f : Field) (t : State) : Prop where
  some : t.regs.get 10 = 1
  result : t.regs.get 11 = x.value
  saved : snapshot t.regs = snapshot r
  updated : Cursor t.mem (ptr+8) (f.len-8)
  writes : Writes m t.mem pos 16

theorem run (p : Plan b allowHigh) (f : Field) (arg : r.get 10 = cursor)
    (link : r.get 1 = f.link) (c : Cursor m ptr f.len)
    {x : Eight} (octets : Octets b.ram m ptr x) :
    ∃ t, program.run b.ram KA.fdtU64 ⟨r,m⟩ 2 = some (f.link,t) ∧ Done r m ptr x f t := by
  have ld := length p f arg c.len
  have a : (startRegs r f).get 10 = cursor := arg
  have addr := pointer p a c.address
  have rd := readBytes (startRegs r f) octets
  obtain ⟨q,computeResult,result,sz,ptr',saved,arg',regs⟩ := execute (pointed r f ptr) x m b.ram
  have endCall := commit p f c (arg'.trans arg) (saved.trans link) ptr' sz
  refine ⟨⟨q.set 10 1,after m (ptr+8) (f.len-8)⟩,Replay.Program.of_sites flat ?_,?_⟩
  · rw [M0.Runtime.Replay.Program.append_sites,ld,Option.bind_some]
    dsimp only
    rw [M0.Runtime.Replay.Program.append_sites,addr,Option.bind_some]
    dsimp only
    rw [M0.Runtime.Replay.Program.append_sites,rd,Option.bind_some]
    dsimp only
    unfold pointed at computeResult
    rw [M0.Runtime.Replay.Program.append_sites,computeResult,Option.bind_some]
    exact endCall
  exact ⟨rfl,result,regs,c.after,effect _ _ _⟩

theorem exhausted (p : Plan b allowHigh) (arg : r.get 10 = cursor) (link : r.get 1 = Field.address.link)
    (len : Report.Word m remPA 8 0) :
    ∃ q, program.run b.ram KA.fdtU64 ⟨r,m⟩ 2 = some (Field.address.link,⟨q,m⟩) ∧
      q.get 10 = 0 ∧ snapshot q = snapshot r := by
  have ld := Allocation.load (r := r) (op := .ld) (d := 12) (rs := 10) (k := 8)
    (npc := pc 2) (pc := KA.fdtU64) (by rw [arg]; kernel_rfl) (by decide +kernel)
    (p.legal (cursor+8) 8) len (by decide)
  have h : Early.run KA.fdtU64 ⟨r,m⟩ (lengthSites ++ endSites) b.ram =
      (Act.run KA.fdtU64 (pc 2) ⟨r,m⟩ (.load .ld 12 10 8) b.ram).bind
        (fun x => Early.run x.1 x.2 (lengthSites.tail ++ endSites) b.ram) := by kernel_rfl
  have ret (s : RegMap) :
      Early.run (pc 2) ⟨(s.set 1 Field.address.link).set 12 0,m⟩
        (lengthSites.tail ++ endSites) b.ram =
        some (Field.address.link,⟨(((s.set 1 Field.address.link).set 12 0).set 11 8).set 10 0,m⟩) := by
    kernel_rfl
  have last := ret r
  rw [set_known _ _ _ link] at last
  refine ⟨((r.set 12 0).set 11 8).set 10 0,Replay.Program.of_sites empty ?_,rfl,rfl⟩
  rw [h,ld]
  exact last

end M0.Runtime.Geometry.Decode
