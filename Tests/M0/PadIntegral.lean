import M0.Runtime.PadIntegral.Sites

/-! Run the decoded fast path on an independent stack and vtable.
A byte array beginning below SP also catches incorrect spill offsets.
A failed replay means only that the selected branch was not taken. -/
namespace Tests.M0.PadIntegral
open MachCSL _root_.M0 M0.Early M0.Runtime M0.Runtime.Format.Console

set_option maxRecDepth 65536
set_option maxHeartbeats 3400000

private def sp := hexSP + 0x180

private def args (positive : PAddr) : RegMap :=
  let r : RegMap := fun i => BitVec.ofNat 64 (i.toNat + 100)
  let r := (((r.set 1 0x8122).set 2 sp).set 10 (sp+64)).set 11 positive
  (((r.set 12 0xffff).set 13 2).set 14 (sp+8)).set 15 3

private def memory (flags : BitVec 32) (width : BitVec 16) : Memory :=
  let xs := write (fun _ => 0xcc) (176+8) 4 0x00336131
  let xs := write (write xs (176+64) 8 0xbabe) (176+72) 8 (sp+96)
  let xs := write (write xs (176+80) 4 flags) (176+84) 2 width
  [⟨physical (sp-176),320,write xs (176+120) 8 0x805588⟩]

private def replay (flags : BitVec 32) (width : BitVec 16) (positive : PAddr) :=
  Early.run integralLayout.entry ⟨args positive,memory flags width⟩ integralCode.sites
    Allocation.imageBank

example :
    (replay 0x62000020 0 1).map (fun (pc,s) =>
      ((pc,s.regs.get 1,s.regs.get 2),(s.regs.get 8,s.regs.get 27),
       (s.regs.get 10,s.regs.get 11,s.regs.get 12),
       s.mem.head?.map (fun span => read span.bytes (176+8) 4))) =
      some ((0x805588,0x8122,sp),(108,127),(0xbabe,sp+8,3),some 0x00336131) := by kernel_rfl

example : (replay 0x62000020 4 1).isNone = true := by decide +kernel
example : (replay 0x62800020 0 1).isNone = true := by decide +kernel
example : (replay 0x62000020 0 0).isNone = true := by decide +kernel

end Tests.M0.PadIntegral
