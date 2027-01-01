import M0.Runtime.Kspace.Table.DirectMap.Relocate
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Reassemble the cursor after the split register and memcpy
transfer. The caller writes the original scratch header only.
Both source level bytes still reside in the final memory, where
separation ownership relates them to the copied doubleword. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open Cursor.New.Return (output)
open Report (Word)
open PadIntegral (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s u v t : State} {d : Nat} {a limit tag x y z q : PAddr} {i n : Nat}

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout
open Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

variable {c : Cursor.Copy.Call}

theorem Relocation.lastByte (h : Relocation c s u v t d tag x y z) (i : Nat) (hi : i < 2)
    {l : BitVec 8} (src : Read imageBank s.mem (output d + BitVec.ofNat 64 (104 + i)) 1 l) :
    owns (GF := GF) t.mem ⊢
      ⌜Read imageBank t.mem (Stack.addr d + 48 + BitVec.ofNat 64 (104 + i)) 1 l⌝ := by
  have high := h.args.room.upper
  have srcAt : output d + BitVec.ofNat 64 (104 + i) = Stack.addr (d+208+(104 + i)) := by
    rw [show output d = Stack.addr (d+208) from Stack.plus d 208,Stack.plus]
  have destAt : Stack.addr d + 48 + BitVec.ofNat 64 (104 + i) = Stack.addr (d+48+(104 + i)) := by
    rw [show Stack.addr d + 48 = Stack.addr (d+48) from Stack.plus d 48,Stack.plus]
  rw [srcAt] at src
  rw [destAt]
  have fromPA := (byte (d+208+(104 + i)) (by omega)).2.2
  have toPA := byte (d+48+(104 + i)) (by omega)
  have prev := h.after (h.before src.2 (by rw [fromPA]; omega)) (by rw [fromPA]; omega)
  obtain ⟨w,_,source,target⟩ := h.suffix 9 (by decide)
  have first := (h.args.room.slot (240 + 8 * 9)).2
  have second := (h.args.room.slot (80 + 8 * 9)).2
  have hs := Segment.subword (GF := GF) (p := physical (Stack.addr (d+208+(104 + i))))
    (i := i) source (by rw [fromPA,first]; omega) (by omega)
  have ht := Segment.subword (GF := GF) (p := physical (Stack.addr (d+48+(104 + i))))
    (i := i) target.2 (by rw [toPA.2.2,second]; omega) (by omega)
  iintro H
  ihave %atSrc := hs $$ H
  ihave %atDst := ht $$ H
  ipureintro
  have eq : nthByte (n := 8) w i = l :=
    congrArg Prod.fst (Option.some.inj (atSrc.symm.trans prev))
  rw [← eq]
  exact ⟨toPA.1,atDst⟩

theorem Initialized.objectAt {source lo hi : PAddr} {g : Cursor.New.Pack.Guard}
    (h : Initialized v t d tag x y z)
    (src : Cursor.New.Return.ObjectAt s.mem a d source lo hi g)
    (args : Cursor.Copy.Ready s d tag x y z) (stage : Cursor.Copy.PostAt c s u d tag x y z)
    (copy : WordCopy.Post u v (Stack.addr d + 80) (Stack.addr d + 240) 10) :
    owns (GF := GF) t.mem ⊢ ⌜Cursor.New.Return.ObjectAt t.mem a d source lo hi g (Stack.addr d + 48)⌝ := by
  have moved : Relocation c s u v t d tag x y z := ⟨args,stage,copy,h⟩
  have pair (i : Nat) (hi : i < 4) {w : PAddr}
      (payload : Read imageBank s.mem (output d + BitVec.ofNat 64 (16 * i + 8)) 8 w) :
      Read imageBank t.mem (Stack.addr d + 48 + BitVec.ofNat 64 (16 * i + 8)) 8 w := by
    rw [show 16 * i + 8 = 8 * (2 * i + 1) by omega] at payload ⊢
    exact moved.word _ (by omega) payload
  have lev := moved.lastByte (GF := GF) 0 (by decide) src.level
  have cur := moved.lastByte (GF := GF) 1 (by decide) src.current
  iintro H
  ihave %level := lev $$ H
  ihave %current := cur $$ H
  ipureintro
  refine ⟨?_,?_,pair _ g.bound src.guard,
    moved.word 8 (by decide) src.token,moved.word 9 (by decide) src.location,
    moved.word 10 (by decide) src.start,moved.word 11 (by decide) src.position,
    moved.word 12 (by decide) src.stop,level,current⟩
  · intro i hi
    have tag := src.tags i hi
    rw [show 16 * i = 8 * (2 * i) by omega] at tag ⊢
    exact moved.word _ (by omega) tag
  intro i hi
  obtain ⟨w,payload⟩ := src.payload i hi
  exact ⟨w,pair i hi payload⟩

theorem Initialized.object (h : Initialized v t d tag x y z)
    (src : Cursor.New.Return.Object s.mem a limit d)
    (args : Cursor.Copy.Ready s d tag x y z) (stage : Cursor.Copy.Post s u d tag x y z)
    (copy : WordCopy.Post u v (Stack.addr d + 80) (Stack.addr d + 240) 10) :
    owns (GF := GF) t.mem ⊢ ⌜Cursor.New.Return.Object t.mem a limit d (Stack.addr d + 48)⌝ :=
  h.objectAt src args stage copy

end M0.Runtime.Kspace.Table.DirectMap
