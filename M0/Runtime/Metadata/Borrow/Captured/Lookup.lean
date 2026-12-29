import M0.Runtime.Metadata.Borrow.Captured.Args
import M0.Runtime.Metadata.Borrow.Lookup.Spec
import M0.Runtime.Metadata.Borrow.Index.Spec
import M0.Runtime.Metadata.Borrow.Setup.Link

/-! Cursor state is unchanged by the closure's local stack stores.
The two reads through a root entry and a captured pointer still see
the same allocator, including the zero metadata upper bound. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early Allocation

set_option maxRecDepth 32768
set_option maxHeartbeats 350000

variable {b : BootConfig} {s t u v w : State} {pages base start tracked root pa pte : PAddr}

theorem Args.afterSetup (args : Args b s) (captured : Capture.Post s t pages)
    (setup : Setup.Post t u base start) : Pool b u.mem := by
  have saved := captured.writes
  rw [args.sp] at saved
  have sp : t.regs.get 2 = Unwind.rootSP := by rw [captured.regs]; exact args.sp
  exact (args.pool.keep saved).keep (setup.footprint sp)

theorem Args.afterLookup (args : Args b s) (captured : Capture.Post s t pages)
    (setup : Setup.Post t u base start) (index : Index.Post u v tracked root)
    (lookup : Lookup.Post v w pa pte) : Pool b w.mem := by
  rw [lookup.mem,index.mem]
  exact args.afterSetup captured setup

end M0.Runtime.Metadata.Borrow.Captured
