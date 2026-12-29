import M0.Runtime.Metadata.Borrow.Allocate.Code
import M0.Runtime.Metadata.Borrow.Descend.Code
import M0.Runtime.Allocation.Memset.Spec

/-! Windows needed by one inlined table request. The three levels
share memset, the PTE encoder and the exhausted-pool branch. -/
namespace M0.Runtime.Metadata.Borrow.Grow
open MachCSL M0.Early Allocation
open Reserve (Level)

def startRows (l : Level) := Reserve.rowsAt l ++ Allocate.rowsAt l
def finishRows (l : Level) := Memset.rows ++ (Install.rowsAt l ++ Descend.rowsAt l)
def rows (l : Level) := startRows l ++ finishRows l

def localRows (l : Level) :=
  Reserve.rowsAt l ++ Choose.rowsAt l ++ Early.code (Commit.success l) ++
    Pack.rowsAt l ++ Early.code (Install.store l) ++ Descend.rowsAt l

def extra := localRows .root ++ localRows .middle ++ localRows .last ++ Early.code Commit.failure

theorem covered (l : Level) :
    rows l ⊆ extra ++ (Encode.rows ++ Memset.rows) := by
  intro x hx
  have includeLevel : x ∈ localRows l → x ∈ extra := by
    intro h
    cases l <;> simp only [extra,List.mem_append,h,true_or,or_true]
  simp only [rows,startRows,finishRows,Allocate.rowsAt,Commit.rowsAt,Install.rowsAt,
    List.mem_append] at hx
  simp only [List.mem_append]
  simp only [localRows,List.mem_append] at includeLevel
  have failure : x ∈ Early.code Commit.failure → x ∈ extra := List.mem_append_right _
  grind only

end M0.Runtime.Metadata.Borrow.Grow
