import M0.DeviceTree.Reservations.InitAccess

/-! Recover the first RAM record after the reserved-memory search, then
insert the kernel record from the loaded offset and linked image. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Reserve
open Geometry M0.Regions M0.Regions.Normalize M0.Rust.PostFdt View Allocation Discover
local instance : Stack.Window := Stack.Window.deep

variable {dt : File} {pa : PAddr} {fw : Nat} {img : Image} {st u : Bytes} {m t : Memory}
  {s : State} {c : Cut} {n : Nat} {b : BootConfig}

theorem tableKept {ds : Bytes} (sep : View.separated m) (has : hasSpan m (span st))
    (d : hasSpan m (Geometry.Normalize.input ds)) (allow : Allows (data img dt) st u)
    (rel : View.simulation.rel (bytes u (tail img pa dt)) t) :
    hasSpan t (Geometry.Normalize.input ds) :=
  asSpan (View.simulation.word rel (Discover.unchanged allow sep has (asWord sep d)
    (show stable (phys destination) 0x3000 by decide +kernel)))

theorem countKept {x : Addr} (sep : View.separated m) (has : hasSpan m (span st))
    (w : Report.Word m Search.gapPA 8 x) (allow : Allows (data img dt) st u)
    (rel : View.simulation.rel (bytes u (tail img pa dt)) t) :
    Report.Word t Search.gapPA 8 x :=
  View.simulation.word rel (Discover.unchanged allow sep has w (by decide +kernel))

theorem stack {e : Env} (pos : e.base = Rust.linearVA pa) (h : Ready img pa dt b s)
    (has : hasSpan s.mem (span st)) :
    Match e st (seed initial [⟨0x9de8,8,.ptr (off dt)⟩,⟨0x9df0,8,.lit (left dt)⟩]).cells := by
  have ptr := (View.field h.context.sep has
    (show (span (fun _ => 0)).covers iter 8 = true by decide +kernel)).mp h.ptr
  have len := (View.field h.context.sep has
    (show (span (fun _ => 0)).covers (iter+8) 8 = true by decide +kernel)).mp h.size
  simp only [Span.read,Span.offset,
    show iter.toNat - Stack.base.toNat = 0x9de8 by decide +kernel,
    show (iter+8).toNat - Stack.base.toNat = 0x9df0 by decide +kernel] at ptr len
  intro q hq
  simp only [seed,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · simpa only [Cell.agrees,trunc8,Value.eval,pos] using ptr
  simpa only [Cell.agrees,trunc8,Value.eval] using len

structure AtInitrd (img : Image) (pa : PAddr) (dt : File) (b : BootConfig) (t : State) : Prop where
  context : Parser.Context b t.mem
  published : Published img pa dt t.mem
  regs : Reserved.known t.regs CollectStart.final = true
  gp : bootGP t.regs
  rows : ∃ ds, hasSpan t.mem (Geometry.Normalize.input ds) ∧ CollectEnd.Pair b ds
  count : Report.Word t.mem Search.gapPA 8 2

variable [platform : Board] (i : Input machine dt pa fw)

theorem kernelFrame (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (r : Ready img pa dt i.config s)
    (trace : Cut.advance (data img dt) (start dt) n = some c) (endOk : empty c = true) :
    ∃ t, program.run i.config.ram pc s (n+3) = some (KA.initramfs,t) ∧
      AtInitrd img pa dt i.config t ∧
      (∀ {a k x}, Report.Word s.mem a k x → Safe a k →
        CollectEnd.Stable a k → Report.Word t.mem a k x) := by
  obtain ⟨st,has⟩ := View.take (base := Stack.base) (n := Stack.size) r.context.frame.lo
  have hi := above ok
  have old := r.published.relate hi r.context.sep has
  obtain ⟨e,base,eq⟩ := environment i (j := 0) mapped (Nat.zero_le _) rfl s.regs
  have pos : e.base = Rust.linearVA pa := by rw [base,location]; simp
  have path := Cut.correct trace
  rw [start,Cut.thaw] at path
  have acc := Discover.access (img := img) i (i.plan h) ok mapped hn base
  obtain ⟨u,small,mem,allow⟩ := run_eq acc (stack pos r has) path
  obtain ⟨dest,args,gp,word⟩ := post endOk mem (by rw [eq]; exact r.gp)
  rw [seed_eq _ _ e _ _ (by rw [eq]; exact r.regs),eq,dest] at small
  change program.run i.config.ram pc _ n = _ at small
  obtain ⟨v,first,rel,free,_⟩ := View.run (s := Stack.frame s.regs st (tail img pa dt)) (t := s) ⟨rfl,old⟩ small
  have sub : View.simulation.rel (bytes u (tail img pa dt)) v.mem := rel.2
  have ctx := Discover.context r.context has allow old sub
    (fun w safe => free (outsideTail (top ok) safe.1) w) (runShape first)
  have flag := free (outsideTail (top ok) (by decide +kernel)) r.published.flag
  have pub := published sub flag
  obtain ⟨ds,hd,row⟩ := r.row
  have out : Report.Word (bytes u (tail img pa dt)) CollectStart.empty 8 0 := by
    rw [bytes,head_word (s := span u)
      (show (span (fun _ => 0)).covers CollectStart.empty 8 = true by decide +kernel)]
    simp only [Span.read,Span.offset,
      show CollectStart.empty.toNat - Stack.base.toNat = 0x9d58 by decide +kernel]
    exact word
  obtain ⟨t,last,d,newCtx⟩ := Parser.kernel i (s := v) h ctx
    (by rw [← rel.1]; exact args) (by rw [← rel.1]; exact gp)
    ⟨ds,tableKept r.context.sep has hd allow sub,row⟩
    (countKept r.context.sep has r.count allow sub) (View.simulation.word sub out)
  refine ⟨t,Replay.Program.chain first last,⟨newCtx,pub.keep ctx.sep hi ?_,d.regs,d.gp,d.rows,d.count⟩,
    fun old far st => d.keep (free (outsideTail (top ok) far.1) old) st⟩
  intro a k w prev lo
  exact d.keep prev (Or.inl (Nat.le_trans (show CollectEnd.table.start + CollectEnd.table.len ≤
    initRoPA.toNat by decide +kernel) lo))

theorem kernel (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (r : Ready img pa dt i.config s)
    (trace : Cut.advance (data img dt) (start dt) n = some c) (endOk : empty c = true) :
    ∃ t, program.run i.config.ram pc s (n+3) = some (KA.initramfs,t) ∧
      AtInitrd img pa dt i.config t := by
  obtain ⟨t,run,post,_⟩ := kernelFrame i h ok mapped hn r trace endOk
  exact ⟨t,run,post⟩

end Reserve

end M0.Runtime.Reloc
