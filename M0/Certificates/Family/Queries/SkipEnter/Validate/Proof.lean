import M0.Certificates.Family.Queries.SkipEnter.Validate.Loop
import M0.Certificates.Family.Queries.SkipEnter.Validate.Init
import M0.Certificates.Family.Queries.SkipEnter.Validate.Lead
import M0.Certificates.Family.Queries.SkipEnter.Validate.Push
import M0.Certificates.Family.Queries.SkipEnter.Validate.Pop

/-! The leading-byte loop advances until alignment or exhaustion.
An aligned slice then uses the word loop and the final byte loop.
The empty slice needs neither case. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

theorem lead {r : Regs} {cs : Cells} {i : Nat} (text : Text mask d j size) (h : Cursor r sp dst ra j size i) (hi : i < size) :
    ∃ n t, Family.run mask d Ascii.leadPC ⟨r,cs⟩ n = some (Ascii.resultPC,Model.mk t cs) ∧
      Live t sp dst ra j size := by
  have inside := text.inside
  have small := text.small
  obtain ⟨u,one,cur⟩ := leading (cs := cs) text h hi
  obtain ⟨z,two,more⟩ := alignment (mask := mask) (d := d) (cs := cs) cur
  by_cases aligned : Ascii.low (addr j) i = 0
  · obtain ⟨n,t,body,done⟩ := choose (cs := cs) text more hi aligned
    refine ⟨n+1+1,t,?_,done⟩
    rw [Family.run,one,Option.bind_some,Family.run,two,ite_eq_left aligned,Option.bind_some]
    exact body
  rw [ite_eq_right aligned] at two
  obtain ⟨v,three,step⟩ := tick (mask := mask) (d := d) (cs := cs) more hi (by omega)
  by_cases lt : i+1 < size
  · obtain ⟨n,t,body,done⟩ := lead (cs := cs) text step lt
    refine ⟨n+1+1+1,t,?_,done⟩
    rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some,
      Family.run,three,ite_eq_left lt,Option.bind_some]
    exact body
  refine ⟨3,v,?_,step.toLive⟩
  rw [Family.run,one,Option.bind_some,Family.run,two,Option.bind_some,
    Family.run,three,ite_eq_right lt,Option.bind_some,Family.run]
termination_by size - i
decreasing_by omega

theorem scan (args : Args s sp dst ra j size) (area : Buffer d sp dst high)
    (text : Text mask d j size) :
    ∃ n t, Family.run mask d KA.fromUtf8 s n =
      some (Ascii.resultPC,Model.mk t (spill s.cells sp s.regs)) ∧ Live t sp dst ra j size := by
  have inside := text.inside
  have small := text.small
  obtain ⟨r,one,h⟩ := push (mask := mask) args area (by omega)
  by_cases z : size = 0
  · refine ⟨1,r,?_,h⟩
    rw [Family.run,one,ite_eq_left z,Option.bind_some,Family.run]
  obtain ⟨u,two,cursor⟩ := init (mask := mask) (d := d) (cs := spill s.cells sp s.regs) h (by omega)
  obtain ⟨n,t,body,done⟩ := lead (cs := spill s.cells sp s.regs) text cursor (by omega)
  refine ⟨n+1+1,t,?_,done⟩
  rw [Family.run,one,ite_eq_right z,Option.bind_some,Family.run,two,Option.bind_some]
  exact body

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
