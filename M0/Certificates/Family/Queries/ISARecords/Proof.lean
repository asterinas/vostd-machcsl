import M0.Certificates.Family.Queries.ISARecords.Spec
import M0.Certificates.Family.Queries.ByteScan.Proof

/-! An arbitrary run of length mismatches preserves the stack and
the entire caller frame apart from a0 and the two iterator registers. -/
namespace M0.Runtime.Reloc.Family.Queries.ISARecords
open MachCSL M0.Early Property ByteScan

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable [w : Stack.Window] {h : Mask} {d : Data}

private theorem probe (s : Model) (len ptr left size : PAddr) (tmp : Value)
    (ok : fetchSize d s.cells (ptr+(-8)) = some size) :
    Family.step h d start (frame s len ptr left tmp) =
      some (if size == len then comparePC else advancePC,frame s len ptr left (.lit size)) := by
  have read : fetch d s.cells .ld (.lit (ptr+(-8))) = some (.lit size) := by
    unfold fetchSize at ok
    obtain ⟨v,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases v <;> cases eq
    exact hit
  let t := frame s len ptr left tmp
  let pc := rv_pc% KA.extensionInit [572]
  let xs := (Blocks.extensionInit_at571.sites.getD []).drop 1
  have code (u : Model) : Family.step h d start u =
      if start = start ∧ Family.permits h u (.load .ld 10 23 0xff8) = true then
        (act d start pc u (.load .ld 10 23 0xff8)).bind fun q =>
            Family.sites h d q.1 q.2 xs
      else none := by
    dsimp +zetaDelta only
    kernel_rfl
  have load : act d start pc t (.load .ld 10 23 0xff8) =
      some (pc,Model.mk (t.regs.set 10 (.lit size)) s.cells) := by
    have addr : (t.regs.get 23).add (.lit ((0xff8 : BitVec 12).signExtend 64)) = some (.lit (ptr+(-8))) := rfl
    rw [act,ite_eq_left (by decide)]
    exact Option.bind_eq_some_iff.mpr ⟨_,addr,Option.bind_eq_some_iff.mpr ⟨_,read,rfl⟩⟩
  have branch : Family.sites h d pc ⟨t.regs.set 10 (.lit size),s.cells⟩ xs =
      some (if size != len then advancePC else comparePC,Model.mk (t.regs.set 10 (.lit size)) s.cells) := by
    dsimp +zetaDelta only
    kernel_rfl
  have same : Model.mk (t.regs.set 10 (.lit size)) s.cells = frame s len ptr left (.lit size) := by
    dsimp only [t,frame]
    apply congrArg (fun r => Model.mk r s.cells)
    funext i
    by_cases eq : i = 10 <;> simp only [Regs.set,eq,ite_true,ite_false]
  rw [code,ite_eq_left ⟨rfl,rfl⟩,load,Option.bind_some]
  change Family.sites h d pc ⟨t.regs.set 10 (.lit size),s.cells⟩ xs = _
  rw [branch,same]
  by_cases eq : size = len <;> simp [eq]

private def effects (ptr left : PAddr) : List Effect :=
  [.core 24 (.lit (left+(-32))), .core 23 (.lit (ptr+32))]

private theorem changed (s : Model) (len ptr left : PAddr) (tmp : Value) :
    output (frame s len ptr left tmp) (effects ptr left) =
      frame s len (ptr+32) (left+(-32)) tmp := by
  simp only [frame,effects,output,List.foldl_cons,List.foldl_nil,Effect.out]
  congr 1
  funext i
  by_cases a : i = 23
  · subst i; rfl
  by_cases b : i = 24
  · subst i; rfl
  simp only [Regs.set,ite_eq_right a,ite_eq_right b]

private theorem atAdvance (s : Model) :
    Family.step h d advancePC s =
      Family.sites h d advancePC s (Blocks.extensionInit_at568.sites.getD []) := by kernel_rfl

private theorem skip (s : Model) (len ptr left : PAddr) (tmp : Value) :
    Family.step h d advancePC (frame s len ptr left tmp) =
      some (if left+(-32) == 0 then exhausted else start, frame s len (ptr+32) (left+(-32)) tmp) := by
  let t := frame s len ptr left tmp
  let pc := rv_pc% KA.extensionInit [570]
  let xs := Blocks.extensionInit_at568.sites.getD []
  have code : Family.step h d advancePC t = Family.sites h d advancePC t xs := atAdvance _
  have update : Family.sites h d advancePC t (xs.take 2) =
      some (pc,output t (effects ptr left)) := by
    apply observed (es := effects ptr left)
    · dsimp +zetaDelta only
      kernel_rfl
    · rfl
  rw [code,← List.take_append_drop 2 xs,appendSites,update,Option.bind_some]
  change Family.sites h d pc (output (frame s len ptr left tmp) (effects ptr left)) (xs.drop 2) = _
  rw [changed]
  dsimp +zetaDelta only
  kernel_rfl

/-- The fuel only partitions a long run. Consuming its last slot
returns the live cursor for a subsequent application of the same rule. -/
theorem run (s : Model) (len ptr left : PAddr) (tmp : Value) {ans : Result} {fuel : Nat}
    (ok : search (fetchSize d s.cells) len fuel ptr left = some ans) :
    Family.run h d start (frame s len ptr left tmp) ans.blocks =
      some (ans.pc,ans.finish s len) := by
  induction fuel generalizing ptr left tmp ans with
  | zero => cases ok
  | succ fuel ih =>
    rw [search] at ok
    obtain ⟨size,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    have one := probe (h := h) s len ptr left size tmp read
    dsimp only at ok
    split at ok
    · rename_i eq
      cases ok
      rw [ite_eq_left eq] at one
      change Family.run h d _ _ 1 = _
      rw [Family.run,one,Option.bind_some]
      rfl
    rename_i neq
    rw [ite_eq_right neq] at one
    have two := skip (h := h) (d := d) s len ptr left (.lit size)
    split at ok
    · rename_i eq
      cases ok
      rw [ite_eq_left eq] at two
      change Family.run h d _ _ 2 = _
      rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some]
      rfl
    rename_i nz
    rw [ite_eq_right nz] at two
    split at ok
    · cases ok
      change Family.run h d _ _ 2 = _
      rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some]
      rfl
    obtain ⟨rest,out,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    change Family.run h d _ _ (rest.blocks+2) = _
    rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some]
    exact ih _ _ _ out

end M0.Runtime.Reloc.Family.Queries.ISARecords
