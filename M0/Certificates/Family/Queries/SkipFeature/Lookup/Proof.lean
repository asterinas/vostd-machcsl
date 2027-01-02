import M0.Certificates.Family.Queries.SkipFeature.Lookup.Compare

/-! Induction on tokens replaces the instruction counts and intermediate
cuts for all parsed records. An unequal key resumes at the advanced cursor,
a NOP jumps to the shared byte loop, and a match returns the first slice. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

open SkipEnter (load)
open SkipEnter.Validate (branch)
open FindNext.Ordinary (loadByte)

private def readCode := rv_sites% KA.initSnapshot [nextPC,rv_pc% KA.cpuProperty [78]]
private def loopCode := rv_sites% KA.initSnapshot [rv_pc% KA.cpuProperty [78],nonePC]

private theorem retry (h : Input f s j len) (room : 4 ≤ len) (bound : len < 2^64) :
    ∃ t, Family.run mask d nextPC s 2 = some (headPC,t) ∧ Ready f t j len := by
  cases s with
  | mk r cs =>
    let a := r.set 10 (.lit (addr len))
    let b := (a.set 11 (.lit 0)).set 11 (.lit 0)
    have first : Family.step mask d nextPC ⟨r,cs⟩ =
        some (rv_pc% KA.cpuProperty [78],⟨a,cs⟩) := by
      have nz : addr len ≠ 0 := by
        intro eq
        have bad := congrArg BitVec.toNat eq
        rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at bad
        change len = 0 at bad
        omega
      change Family.sites mask d nextPC ⟨r,cs⟩ readCode = _
      unfold readCode
      rw [load (r:=r) 10 2 8 (.lit (addr len)) h.stack h.pos.left.load,
        branch (r:=a) .BEQ 10 0 10 (addr len) 0 nonePC (rv_pc% KA.cpuProperty [78]) rfl rfl]
      simp only [bcond,beq_iff_eq,ite_eq_right nz]
    have last : Family.step mask d (rv_pc% KA.cpuProperty [78]) ⟨a,cs⟩ =
        some (headPC,⟨b,cs⟩) := by
      change Family.sites mask d (rv_pc% KA.cpuProperty [78]) ⟨a,cs⟩ loopCode = _
      unfold loopCode
      rw [loadByte (r:=a) 11 2 72 0 h.stack rfl h.saved.flag]
      rfl
    refine ⟨⟨b,cs⟩,?_,⟨⟨⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      h.saved,h.pos⟩,rfl⟩⟩
    rw [Family.run,first,Option.bind_some,Family.run,last]
    rfl

private theorem visit (start : Start f s j (limit-j) pc) (valid : f.valid mask)
    (small : dt.size < 2^32) (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (record : SkipProperty.Record dt mask limit j stop key) :
    ∃ n t, Family.run mask (f.data img dt) pc s n =
      some (if matchesKey f (f.data img dt) dt j key.length then somePC else nextPC,t) ∧
      Input f t stop (limit-stop) ∧ Found f t dt j := by
  have src : Source (f.data img dt) dt := ⟨rfl,rfl,by omega⟩
  have room := record.payload
  have size := record.limitOk
  unfold SkipProperty.used at room
  obtain ⟨n,u,read,tagged⟩ := inspect start valid src (by omega) (by omega) record.tag (by decide)
  have test : Family.step mask (f.data img dt) checkPC u = some (parsePC,u) :=
    dispatch tagged valid (by decide)
  obtain ⟨m,v,body,input,found⟩ := parse tagged.toInput valid small ro record
  obtain ⟨k,t,code,out,field⟩ := choose input found src valid record
  change Family.run _ _ _ _ _ = some (checkPC,u) at read
  refine ⟨n+(m+k+1),t,?_,out,field⟩
  rw [run_split,read,Option.bind_some,Family.run,test,Option.bind_some,run_split,body,Option.bind_some]
  exact code

theorem Search.run (valid : f.valid mask) (small : dt.size < 2^32) (size : limit ≤ dt.size)
    (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (search : Search f (f.data img dt) dt mask limit j n q)
    (start : Start f s j (limit-j) pc) :
    ∃ m t, Family.run mask (f.data img dt) pc s m = some (resultPC q,t) ∧ Result f t dt q := by
  have src : Source (f.data img dt) dt := ⟨rfl,rfl,by omega⟩
  induction search generalizing s pc with
  | @absent j k room tag word =>
    obtain ⟨m,t,read,atTag⟩ := inspect start valid src (by omega) (by omega) word (by omega)
    have last := dispatch (d:=f.data img dt) atTag valid (by omega)
    rw [tagExit,ite_eq_right (show k ≠ 4 by omega)] at read
    rw [ite_eq_right (show k ≠ 3 by omega)] at last
    refine ⟨m+1,t,?_,atTag.toLive,fun _ eq => by cases eq⟩
    rw [run_split,read,Option.bind_some,Family.run,last]
    rfl
  | @pad j n q word tail ih =>
    have rest := tail.room
    obtain ⟨m,t,read,atTag⟩ := inspect start valid src (by omega) (by omega) word (by decide)
    obtain ⟨u,step,ahead⟩ := Lookup.pad (img:=img) (dt:=dt) atTag valid (by omega) (by omega)
    rw [show limit-j-4 = limit-(j+4) by omega] at ahead
    obtain ⟨k,v,path,done⟩ := ih (.again ahead)
    change Family.run _ _ _ _ _ = some (padPC,t) at read
    refine ⟨m+(k+1),v,?_,done⟩
    rw [run_split,read,Option.bind_some,Family.run,step,Option.bind_some]
    exact path
  | found record hit =>
    obtain ⟨m,t,body,out,field⟩ := visit start valid small ro record
    rw [ite_eq_left hit] at body
    exact ⟨m,t,body,out.toLive,by intro j eq; cases eq; exact field⟩
  | more record miss tail ih =>
    obtain ⟨m,t,body,out,_⟩ := visit start valid small ro record
    rw [miss,ite_eq_right (by decide)] at body
    have rest := tail.room
    obtain ⟨u,step,ready⟩ := retry (mask:=mask) (d:=f.data img dt) out (by omega) (by omega)
    obtain ⟨k,v,path,done⟩ := ih (.first ready)
    refine ⟨m+(2+k),v,?_,done⟩
    rw [run_split,body,Option.bind_some,run_split,step,Option.bind_some]
    exact path

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
