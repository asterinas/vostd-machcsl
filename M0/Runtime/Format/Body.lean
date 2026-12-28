import M0.Runtime.Format.Inner

/-! Read the literal bytes in the nested format string from the live
read-only spans. The link check is independent of the boot configuration. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)
open Metadata (message argArray)

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

def textBytes (s : String) : List (BitVec 8) :=
  s.toUTF8.data.toList.map (fun b => b.toBitVec)

def body := textBytes "Initializing frame metadata for physical memory "

theorem bodyShape : body.length = 48 ∧ body = 0x49 :: body.tail := by decide +kernel

def bytesOK (img : Image) (limit : PAddr) : PAddr → List (BitVec 8) → Bool
  | pos, [] => pos == limit
  | pos, x::xs => pos != limit && legal pos 1 Allocation.imageBank &&
      (constants img).covers (physical pos) 1 && (constants img).read (physical pos) 1 == x &&
      bytesOK img limit (pos+1) xs

variable {img : Image} {m : Memory} {st : Bytes} {limit pos : PAddr} {xs : List (BitVec 8)}

theorem readable_of_checked (ok : bytesOK img limit pos xs = true) (ro : ReadOnly img m) :
    readable Allocation.imageBank m limit pos xs := by
  induction xs generalizing pos with
  | nil =>
    rw [bytesOK] at ok
    exact beq_iff_eq.mp ok
  | cons x xs ih =>
    simp only [bytesOK,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨ne,legalByte⟩,hit⟩,value⟩,tail⟩ := ok
    exact ⟨ne,legalByte,Literal.word (show Literal img pos 1 x from ⟨hit,value⟩) ro,ih tail⟩

structure Body (img : Image) : Prop where
  size : Literal img message 1 48
  text : bytesOK img (message+49) (message+1) body = true

theorem Body.first (h : Body img) : Literal img (message+1) 1 0x49 := by
  have ok := h.text
  rw [bodyShape.2,bytesOK] at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.2,ok.1.2⟩

theorem Body.tail (h : Body img) (ro : ReadOnly img m) :
    readable Allocation.imageBank m (message+49) (message+1+1) body.tail := by
  have ok := h.text
  rw [bodyShape.2] at ok
  exact (readable_of_checked ok ro).2.2.2

def childBytes (r : RegMap) (v : PAddr) (st : Bytes) :=
  innerSaved (childRegs r v st) (childStack r v st)

theorem innerRun (r : RegMap) (v : PAddr) (data : Tables img) (h : Body img)
    (pair : read st 0x3e58 8 = message ∧ read st 0x3e60 8 = argArray)
    (ro : ReadOnly img (Node.Cpus.memory (childStack r v st) m)) :
    Early.run KA.fmtWrite (frame (childRegs r v st) (childStack r v st) m) innerPath
      Allocation.imageBank =
    some (requestPC,frame (innerRequest (childRegs r v st)) (childBytes r v st) m) := by
  obtain ⟨sp,_,a0,a1,a2,a3⟩ := childArgs r v st
  have mem : ReadOnly img (Node.Cpus.memory (childBytes r v st) m) := ReadOnly.newStack ro (childBytes r v st)
  have run := chain (innerEntry sp a0 a1 (a3.trans pair.2))
    (chain (innerSelect (a2.trans pair.1) data h.size mem) (innerWriter _ h.first mem))
  simpa only [innerPath,List.append_assoc,childBytes] using run

end M0.Runtime.Format.Console
