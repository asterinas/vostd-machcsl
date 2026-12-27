import M0.Runtime.Geometry.Parser
import M0.Runtime.Geometry.DecodeInput
import M0.DeviceTree.Header

/-! Pass the saved frame, DTB and linked kernel metadata through the
memory parser. The header length comes from the high half of the third
published FDT record word, as read by the linked LWU. -/

namespace M0.Runtime.Geometry.Parser
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions M0.Regions.Normalize
open M0.Runtime.View M0.Runtime.Allocation M0.Rust.PostFdt
open private M0.Runtime.Geometry.Parser.frame from M0.Runtime.Geometry.Parser

set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

structure Context (b : BootConfig) (m : Memory) : Prop where
  frame : Frame m
  sep : View.separated m
  addr : Report.Word m CollectEnd.saved 8 b.dtb
  len : Report.Word m CollectEnd.header 4 (BitVec.ofNat 32 b.dtbBytes)
  offset : Report.Word m CollectStart.offsetPA 8 KA.linked.offset

private theorem preserve {b : BootConfig} {m t : Memory}
    (h : Context b m) (shape : t.map area = m.map area)
    (keep : ∀ {a n v}, Report.Word m a n v → DecodeRoute.Stable a n ∧ CollectEnd.Stable a n →
      Report.Word t a n v) : Context b t := by
  have links : Return.Links t := ⟨keep h.frame.links.ra (by decide +kernel),
    keep h.frame.links.info (by decide +kernel),keep h.frame.links.flag (by decide +kernel),
    keep h.frame.links.tail (by decide +kernel)⟩
  have f := M0.Runtime.Geometry.Parser.frame
    (stable := fun a n => DecodeRoute.Stable a n ∧ CollectEnd.Stable a n) h.frame shape keep
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) links
  exact ⟨f,by unfold View.separated; rw [shape]; exact h.sep,
    keep h.addr (by decide +kernel),keep h.len (by decide +kernel),keep h.offset (by decide +kernel)⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
  (i : Input machine dt pa fw) {s : State}

private theorem plan (h : Suitable i.config) : Plan i.config :=
  Allocation.fromInput i (i.validLayout h) (h.room i.supported.valid)

private theorem header {m : Memory} (sep : View.separated m)
    (record : Report.Word m (globalPA+16) 8 (Input.record pa dt 2)) :
    Report.Word m CollectEnd.header 4 (BitVec.ofNat 32 i.config.dtbBytes) := by
  have hit : (Metadata.slot (globalPA+16) 8 (Input.record pa dt 2)).covers CollectEnd.header 4 =
      true := by
    change (Metadata.slot (globalPA+16) 8 0).covers CollectEnd.header 4 = true
    decide +kernel
  rw [View.field sep (Metadata.extract record) hit]
  have off : (Metadata.slot (globalPA+16) 8 (Input.record pa dt 2)).offset CollectEnd.header = 4 := by
    change (Metadata.slot (globalPA+16) 8 0).offset CollectEnd.header = 4
    decide +kernel
  rw [Span.read,off]
  have eq : BitVec.ofNat 32 i.config.dtbBytes = Rust.Fdt.word (Dtb.byte dt) 1 := by
    change BitVec.ofNat 32 dt.size = _
    rw [← i.header.2,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [eq]
  apply bv_eq_of_bytes (n := 4)
  intro j hj
  rw [nth_read _ _ _ _ hj]
  change nthByte (n := 8) (Rust.Fdt.word (Dtb.byte dt) 1 ++ Rust.Fdt.word (Dtb.byte dt) 0) (4+j) = _
  apply BitVec.eq_of_getLsbD_eq
  intro bit hb
  simp only [nthByte,BitVec.getLsbD_extractLsb',hb,decide_true,Bool.true_and,
    BitVec.getLsbD_append,ite_eq_right (show ¬ 8 * (4+j) + bit < 32 by omega),
    show 8 * (4+j) + bit-32 = 8*j+bit by omega]

theorem start (h : Suitable i.config) (initial : Start i.config s)
    (record : Report.Word s.mem (globalPA+16) 8 (Input.record pa dt 2))
    (loaded : Report.Word s.mem CollectStart.offsetPA 8 KA.linked.offset) :
    ∃ t, program.run i.config.ram Args.returnPC s 2063 = some (KA.fdtMemory,t) ∧
      Ready i.config s.mem t ∧ Context i.config t.mem := by
  obtain ⟨t,trace,d⟩ := enter (plan i h) initial
  exact ⟨t,trace,d,d.frame,d.sep,d.saved,d.keep (header i initial.sep record) (by decide +kernel),
    d.keep loaded (by decide +kernel)⟩

theorem memory (h : Suitable i.config) {k : Fin i.config.harts} {a : Reset.Args}
    (stub : i.Stub k a) (c : Context i.config s.mem)
    (regs : Reserved.known s.regs DecodeStart.initial = true) (gp : bootGP s.regs)
    (file : View.hasSpan s.mem (Decode.blob pa dt))
    (iterator : DecodeStart.Iterator s.mem
      (Rust.linearVA pa + BitVec.ofNat 64 ((DecodeRoute.offset dt).getD 0)))
    (count : Report.Word s.mem Search.gapPA 8 0) :
    ∃ t, program.run i.config.ram DecodeStart.pc s 23 = some (KA.reservations,t) ∧
      DecodeRoute.Done i.config s.mem t ∧ Context i.config t.mem := by
  obtain ⟨t,trace,d⟩ := DecodeRoute.fromInput i (plan i h) stub.mapped
    (s := s) ⟨c.sep,c.frame.lo,regs,gp,by rw [i.address]; exact file,
      by rw [i.address]; exact iterator,count⟩
  exact ⟨t,trace,d,preserve c d.shape (fun w k => d.keep w k.1)⟩

theorem kernel (h : Suitable i.config) (c : Context i.config s.mem)
    (regs : Reserved.known s.regs CollectStart.initial = true) (gp : bootGP s.regs)
    (row : ∃ ds, hasSpan s.mem (Geometry.Normalize.input ds) ∧ (ramFor i.config).atOffset ds 0)
    (count : Report.Word s.mem Search.gapPA 8 1)
    (reserved : Report.Word s.mem CollectStart.empty 8 0) :
    ∃ t, program.run i.config.ram CollectStart.pc s 3 = some (KA.initramfs,t) ∧
      CollectStart.Done i.config s.mem t ∧ Context i.config t.mem := by
  obtain ⟨t,trace,d⟩ := CollectStart.run (plan i h) (s := s) ⟨c.sep,regs,gp,row,count,reserved,c.offset⟩
  exact ⟨t,trace,d,preserve c d.shape (fun w k => d.keep w k.2)⟩

theorem publish (h : Suitable i.config) (c : Context i.config s.mem)
    (regs : Reserved.known s.regs CollectEnd.initial = true) (gp : bootGP s.regs)
    (rows : ∃ ds, hasSpan s.mem (Geometry.Normalize.input ds) ∧ CollectEnd.Pair i.config ds)
    (count : Report.Word s.mem Search.gapPA 8 2)
    (initrd : Report.Word s.mem (phys Regions.source) 8 0) :
    ∃ t, program.run i.config.ram CollectEnd.pc s 5386 = some (KA.extensionInit,t) ∧
      Bridge.Done i.config s.mem t := by
  have len : dt.size < 2^32 := i.header.2 ▸ (Rust.Fdt.word (Dtb.byte dt) 1).isLt
  exact finish (plan i h) len ⟨c.sep,regs,gp,rows,count,initrd,c.addr,c.len⟩ c.frame

end M0.Runtime.Geometry.Parser
