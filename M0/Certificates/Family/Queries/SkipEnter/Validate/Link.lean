import M0.Certificates.Family.Queries.SkipEnter.Validate.Proof
import M0.Certificates.Family.Queries.SkipEnter.Validate.Start

/-! Link the complete ASCII path in core::str::from_utf8 to the
skip_current_node cursor update. No node-name template is needed. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot)

set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {s t : Model} {r : Regs} {cs : Cells}
  {sp cur p n a dst high ra : PAddr} {caller v : Value} {j len size i : Nat}

/-- The same validator is called with different result slots and return
addresses for structure names and names in the strings block. -/
theorem check (args : Args s sp dst ra j size) (area : Buffer d sp dst high)
    (text : Text mask d j size) :
    ∃ n t, Family.run mask d KA.fromUtf8 s n = some (jumpPc ra,t) ∧
      Success s t sp dst high j size := by
  obtain ⟨n,u,pre,live⟩ := scan args area text
  obtain ⟨t,post,done⟩ := pop (s := s) (mask := mask) area live
  refine ⟨n+2,t,?_,done⟩
  rw [run_split,pre,Option.bind_some]
  exact post

theorem validate (args : Utf8 s sp cur caller j len size) (area : Area d sp)
    (text : Text mask d j size) :
    ∃ n t, Family.run mask d KA.fromUtf8 s n = some (SkipReturn.utfReturn,t) ∧
      SkipReturn.NameInput t sp cur caller j len size ∧ High s.regs t.regs ∧ Above s.cells t.cells sp := by
  have area' : Buffer d sp (sp+8) (sp+40) := by
    refine ⟨area.spill,area.off,area.tag,area.ptr,area.size,area.before,?_,?_,?_⟩
    · rw [BitVec.add_assoc,show (8:PAddr)+8 = 16 by decide]
      exact area.ordered
    · rw [BitVec.add_assoc,show (8:PAddr)+8 = 16 by decide,
        BitVec.add_assoc,show (8:PAddr)+16 = 24 by decide]
      exact area.tail
    rw [BitVec.add_assoc,show (8:PAddr)+16 = 24 by decide]
    exact area.clear
  have input : Args s sp (sp+8) afterUtf8 j size :=
    ⟨args.returnAt,args.stack,args.result,args.text,args.count⟩
  obtain ⟨n,t,run,ok⟩ := check input area' text
  have sizeSlot := ok.sizeSlot
  rw [BitVec.add_assoc,show (8:PAddr)+16 = 24 by decide] at sizeSlot
  exact ⟨n,t,run,⟨⟨ok.stack,ok.s0.trans args.cursor,ok.s1.trans args.arg⟩,
    ok.s2.trans args.pos,ok.s3.trans args.left,ok.tag,sizeSlot⟩,
    ⟨ok.s4,ok.s5,ok.s6,ok.s7,ok.s8,ok.s9,ok.s10,ok.s11⟩,ok.above⟩

end M0.Runtime.Reloc.Family.Queries.SkipEnter.Validate
