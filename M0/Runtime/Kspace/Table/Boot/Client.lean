import M0.Runtime.Kspace.Refill.Link
import M0.Runtime.Kspace.Table.Claim.Link

/-! The allocator has delivered a usable descriptor and the caller
still owns its result buffer. This does not imply that the payload
page itself is writable by the kernel. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}

structure Client (b : BootConfig) (s : State) (a sp : PAddr) (x : BitVec 32) : Prop where
  ready : Claim.Ready b s a (sp+8)
  metadata : s.regs.get 12 = Dispatch.level4
  stack : s.regs.get 2 = sp
  ret : s.regs.get 1 = Dispatch.returnPC
  gp : s.regs.get 3 = KA.cpuLocal
  space : Walk.StackSpace s.mem
  distinct : apart (physical (sp+8)) 16 preemptPA 4
  counter : Word s.mem preemptPA 4 x

theorem buffer (stack : Framed s.mem) : Resolve.Output (Next.tableSP+8) s.mem :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, stack.has (by decide +kernel),
    stack.has (by decide +kernel),stack.has (by decide +kernel),by decide +kernel, by decide +kernel⟩

theorem delivered (p : Plan b) (src : Refill.Source img b s) (count : Word s.mem preemptPA 4 x)
    (grant : Refill.granted b) (h : Refill.Result img b s u)
    {y} (out : Refill.Returned b u v y (Refill.freeBefore b))
    (dispatch : Dispatch.Post v t (Refill.success b)) :
    Client b t (Refill.block b) Next.tableSP x := by
  obtain ⟨l,j,w,issue,balance,progress⟩ := h.trace
  have intact : Writes j.mem u.mem initStackPA initStackSize := balance.mem ▸ progress.stack
  obtain ⟨_,_,_,step,done⟩ := out.trace
  have stack := out.receipt.stack.keep (step.shape.trans done.shape)
  have bounds := issue.search.track src
  obtain ⟨_,addr,sp⟩ := Dispatch.ready out
  obtain ⟨dest,arg,level,shared,ret⟩ := dispatch.args (by simpa [Refill.success] using grant)
  have slots : Track.Published (Track.region b) v.mem :=
    ⟨done.keep (step.shared (intact.keep (issue.keep bounds.beginAt) (by decide +kernel))),
      done.keep (step.shared (intact.keep (issue.keep bounds.endAt) (by decide +kernel)))⟩
  have counter := done.keep (step.shared (intact.keep (issue.keep (issue.search.keep count))
    (by decide +kernel)))
  refine ⟨⟨arg.trans (addr grant),dest.trans (congrArg (· + 8) sp),shared,
      (out.receipt.interior grant).frame,?_,?_,?_,by decide +kernel⟩,level,
    (dispatch.keeps 2 (by decide)).trans sp,ret,
    (dispatch.keeps 3 (by decide)).trans done.result.2.2.1,?_,by decide +kernel,?_⟩
  all_goals rw [dispatch.mem]
  · exact slots
  · exact (out.pages p grant).1
  · exact buffer stack
  · exact stack.space
  exact counter

end M0.Runtime.Kspace.Table.Boot
