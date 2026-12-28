import M0.Runtime.Format.Serial
import M0.Runtime.ReserveCode

/-! Verify the loop following a console call on a variable nonempty
slice. The cursor must only hit the end pointer after the last byte.
Both firmware return values are arbitrary. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

def loopSnapshot : Binary.Snapshot :=
  [⟨(writerPC + 0x10).toNat,24,0x717980824501fec519e386aa00168513000000730006c503⟩]

def advancePC := requestPC + 4
def returnPC := KA.fmtWrite + 0x5c
def advance : List Site := rv_sites% loopSnapshot [advancePC,writerPC+0x1e]
def again : List Site := rv_sites% loopSnapshot [writerPC+0x1e,writerPC+0x22] ++
  rv_sites% loopSnapshot [writerPC+0x10,requestPC]
def done : List Site := rv_sites% loopSnapshot [writerPC+0x1e,writerPC+0x26]
def service : Switch.Code := [(requestPC,Sbi.call)]
def code := service ++ (Early.code (advance ++ again) ++ Early.code (advance ++ done))

def readable (bank : RamBank) (m : Memory) (limit : PAddr) : PAddr → List (BitVec 8) → Prop
  | pos, [] => pos = limit
  | pos, x::xs => pos ≠ limit ∧ legal pos 1 bank = true ∧
      Report.Word m (physical pos) 1 x ∧ readable bank m limit (pos+1) xs

structure Live (dest : PAddr) (r : RegMap) (pos limit : PAddr) (byte : BitVec 8) : Prop where
  link : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = dest
  selector : r.get 16 = 2
  extension : r.get 17 = 0x4442434e
  cursor : r.get 13 = pos
  bound : r.get 12 = limit
  data : r.get 10 = BitVec.setWidth 64 byte

def updated (r : RegMap) (p err value : PAddr) :=
  ((Sbi.resultRegs r err value).set 10 (p+1)).set 13 (p+1)

def sent (r : RegMap) (limit value : PAddr) := ((r.set 11 value).set 13 limit).set 10 0

variable {dest pos limit : PAddr} {byte x : BitVec 8} {r : RegMap} {st : Bytes} {rest : Memory}

theorem increment (live : Live dest r pos limit byte) (err val : PAddr) :
    Early.run advancePC (frame (Sbi.resultRegs r err val) st rest) advance Allocation.imageBank =
      some (writerPC+0x1e,frame (updated r pos err val) st rest) := by
  have cur : (Sbi.resultRegs r err val).get 13 = pos := live.cursor
  unfold advance
  rw [Node.core (writerPC+0x1c) 10 (applyWord (· + ·) ((Sbi.resultRegs r err val).get 13) 1),cur,applyWord_eq,
    Node.core (writerPC+0x1e) 13 (applyWord (· + ·) 0#64 (pos+1)),applyWord_eq,BitVec.zero_add]
  rfl

private theorem updated_live (live : Live dest r pos limit byte) (err val : PAddr) :
    (updated r pos err val).get 10 = pos+1 ∧ (updated r pos err val).get 12 = limit ∧
    (updated r pos err val).get 13 = pos+1 := ⟨rfl,live.bound,rfl⟩

theorem loopStep (live : Live dest r pos limit byte) (err val : PAddr)
    (ne : pos+1 ≠ limit) (legalByte : legal (pos+1) 1 Allocation.imageBank = true)
    (word : Report.Word (Node.Cpus.memory st rest) (physical (pos+1)) 1 x) :
    let t := (updated r pos err val).set 10 (BitVec.setWidth 64 x)
    Early.run advancePC (frame (Sbi.resultRegs r err val) st rest) (advance ++ again)
        Allocation.imageBank = some (requestPC,frame t st rest) ∧ Live dest t (pos+1) limit x := by
  refine ⟨chain (increment live err val) ?_,live.link,live.selector,live.extension,rfl,live.bound,rfl⟩
  obtain ⟨a,b,c⟩ := updated_live live err val
  have take : bcond .BNE ((updated r pos err val).get 10) ((updated r pos err val).get 12) = true := by
    rw [bcond,a,b]
    exact bne_iff_ne.mpr ne
  dsimp only [again,List.cons_append,List.nil_append]
  rw [Node.branch .BNE 10 12 0x1ff2 true (writerPC+0x10) take,
    load .lbu 10 13 0 (pos+1) requestPC word (by rw [effective,c]; exact BitVec.add_zero _)
      (hl := legalByte)]
  rfl

theorem lastStep (live : Live dest r pos limit byte) (err val : PAddr) (last : pos+1 = limit) :
    Early.run advancePC (frame (Sbi.resultRegs r err val) st rest) (advance ++ done)
        Allocation.imageBank = some (dest,frame (sent r limit val) st rest) := by
  apply chain (increment live err val)
  obtain ⟨a,b,_⟩ := updated_live live err val
  have skip : bcond .BNE ((updated r pos err val).get 10) ((updated r pos err val).get 12) = false := by
    rw [bcond,a,b,last]; simp
  unfold done
  rw [Node.branch .BNE 10 12 0x1ff2 false (writerPC+0x22) skip]
  have eq : ((updated r pos err val).set 10 0) = sent r limit val := by
    subst limit
    funext i
    simp only [updated,Sbi.resultRegs,sent,RegMap.set]
    split <;> simp_all
  rw [Node.core (writerPC+0x24) 10 0,eq]
  have target : withWord ((sent r limit val).get 1) (fun x => jumpPc (x + 0#64)) = dest := live.link
  rw [← target]
  show Early.run _ _ _ _ = some _
  kernel_rfl

theorem sent_next (r : RegMap) (p q e v w : PAddr) (x : BitVec 8) :
    sent ((updated r p e v).set 10 (BitVec.setWidth 64 x)) q w = sent r q w := by
  funext i
  simp only [updated,Sbi.resultRegs,sent,RegMap.set]
  grind

end M0.Runtime.Format.Console
