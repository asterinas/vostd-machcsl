import M0.DeviceTree.Reservations.ReserveRun

/-! Run the final initramfs check. The two rows survive the lookup and
the last parser branch adds the DTB, normalizes the table and publishes
the six resulting regions. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Reserve
open Geometry M0.Regions M0.Rust.PostFdt View Allocation Discover

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat} {img : Image}
    (i : Input machine dt pa fw) {s : State} {c : Cut} {n k j : Nat}

local instance : Stack.Window := Stack.Window.deep

theorem collectFrame (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (r : AtInitrd img pa dt i.config s)
    (trace : Cut.advance (initData img dt) initStart k = some c) (endOk : noInitrd c = true) :
    ∃ v, program.run i.config.ram KA.initramfs s k = some (CollectEnd.pc,v) ∧
      CollectEnd.Source i.config v ∧ Bridge.Saved v.mem ∧ Published img pa dt v.mem ∧
        (∀ {a n x}, Report.Word s.mem a n x → Safe a n → Report.Word v.mem a n x) := by
  obtain ⟨st,has⟩ := View.take (base := Stack.base) (n := Stack.size) r.context.frame.lo
  have hi := above ok
  have old := r.published.relate hi r.context.sep has
  have full := embed (top ok) r.context.sep old r.published.flag
  obtain ⟨e,base,eq⟩ := environment i (j := 0) mapped (Nat.zero_le _) rfl s.regs
  have path := Cut.correct trace
  rw [initStart,Cut.thaw] at path
  have acc := Reserve.access (img := img) i (i.plan h) ok mapped hn base
  have init : Match e st (seed CollectStart.final []).cells := by intro v hv; cases hv
  obtain ⟨u,small,mem,allow⟩ := run_eq acc init path
  obtain ⟨dest,args,gp,word⟩ := post endOk mem (by rw [eq]; exact r.gp)
  rw [seed_eq _ _ e _ _ (by rw [eq]; exact r.regs),eq,dest] at small
  change program.run i.config.ram KA.initramfs _ k = _ at small
  obtain ⟨v,first,rel,free,_⟩ := View.run (s := Stack.frame s.regs st (extra img pa dt))
    (t := s) ⟨rfl,full⟩ small
  have sub := restrict (img := img) (dt := dt) (st := u) hi (m := v.mem) rel.2
  have kept : Allows (data img dt) st u := allow
  have ctx := Discover.context r.context has kept old sub
    (fun w hw => free (safe (top ok) hw) w) (runShape first)
  obtain ⟨ds,hd,rows⟩ := r.rows
  have out : Report.Word (bytes u (tail img pa dt)) (phys M0.Regions.source) 8 0 := by
    rw [bytes,head_word (s := span u)
      (show (span (fun _ => 0)).covers (phys M0.Regions.source) 8 = true by decide +kernel)]
    simp only [Span.read,Span.offset,
      show (phys M0.Regions.source).toNat - Stack.base.toNat = 0x9e08 by decide +kernel]
    exact word
  have src : CollectEnd.Source i.config v :=
    ⟨ctx.sep,by rw [← rel.1]; exact args,by rw [← rel.1]; exact gp,
      ⟨ds,tableKept r.context.sep has hd kept sub,rows⟩,
      countKept r.context.sep has r.count kept sub,View.simulation.word sub out,ctx.addr,ctx.len⟩
  have flag : Report.Word (bytes u (extra img pa dt)) oncePA 4 2 := by
    have slot : hasSpan (bytes u (extra img pa dt)) flagSlot :=
      ⟨_,List.mem_of_getElem? (i := 1) rfl,Subspan.refl _⟩
    rw [View.field (extended (top ok)) slot (by decide +kernel)]
    decide +kernel
  exact ⟨v,first,src,ctx.frame,
    published sub (View.simulation.word rel.2 flag),
    fun old far => free (safe (top ok) far) old⟩

theorem publishFrame (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (r : AtInitrd img pa dt i.config s)
    (trace : Cut.advance (initData img dt) initStart k = some c) (endOk : noInitrd c = true) :
    ∃ t, program.run i.config.ram KA.initramfs s (k+5386) = some (KA.extensionInit,t) ∧
      ∃ m, Bridge.Done i.config m t ∧ View.separated m ∧ Published img pa dt m ∧
        (∀ {a n x}, Report.Word s.mem a n x → Safe a n → Report.Word m a n x) := by
  obtain ⟨v,first,src,saved,pub,keep⟩ := collectFrame i h ok mapped hn r trace endOk
  obtain ⟨t,last,d⟩ := Parser.finish (i.plan h) (Parser.dtbSize i) src saved
  exact ⟨t,Replay.Program.chain first last,v.mem,d,src.sep,pub,keep⟩

theorem publish (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (r : AtInitrd img pa dt i.config s)
    (trace : Cut.advance (initData img dt) initStart k = some c) (endOk : noInitrd c = true) :
    ∃ t, program.run i.config.ram KA.initramfs s (k+5386) = some (KA.extensionInit,t) ∧
      ∃ m, Bridge.Done i.config m t := by
  obtain ⟨t,run,m,done,_⟩ := publishFrame i h ok mapped hn r trace endOk
  exact ⟨t,run,m,done⟩

def blocks (n k : Nat) := 4 + (n+3) + (k+5386)

theorem execute (h : Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39) (hn : Node.NoLeadingNop dt)
    (r : i.AtReservations img j s) (cert : Verified img dt n k) :
    ∃ t, program.run i.config.ram KA.reservations s (blocks n k) = some (KA.extensionInit,t) ∧
      ∃ m, Bridge.Done i.config m t := by
  obtain ⟨bound,⟨_,lookup,empty⟩,_,check,absent⟩ := cert
  obtain ⟨v,openMap,ready⟩ := prepare i (i.plan h) ok r bound
  obtain ⟨w,first,init⟩ := kernel i h ok mapped hn ready lookup empty
  obtain ⟨t,last,result⟩ := publish i h ok mapped hn init check absent
  exact ⟨t,Replay.Program.chain (Replay.Program.chain openMap first) last,result⟩

end Reserve

end M0.Runtime.Reloc
