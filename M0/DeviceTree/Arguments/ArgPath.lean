import M0.DeviceTree.Arguments.Backing

/-! Apply the checked symbolic path to the boot stack. The zero
initramfs discriminant now comes from executing the compiled reader.
The parser can immediately reuse its frame and both saved return PCs. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Args
open M0.Rust.PostFdt Geometry Report M0.Regions

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) {img : Image} {n : Nat}

theorem result {c : Cut} {e : Env} {u : Bytes}
    (h : Geometry.Suitable i.config allowHigh) (final : Final c)
    (init : e.regs = inputRegs pa dt (seed pa)) (mem : Match e u c.model.cells) :
    let t := c.model.atFrame e u (memory i img)
    Parser.Start i.config t := by
  have src := source i img h u
  obtain ⟨_,a2,a3,a8,a9,a18,a19,a22,empty⟩ := final
  change Parser.Start i.config ⟨c.model.regs.eval e,memory i img u⟩
  refine ⟨⟨sep i img h u,src.lo,src.hi,?_,?_,?_,?_⟩,src.dest,src.saved,src.flag⟩
  · change (c.model.regs.eval e).get 3 = _
    rw [Regs.eval_get,a3,Value.eval,init]
    rfl
  · change Reserved.known (c.model.regs.eval e) _ = true
    simp only [Reserved.known,ParseCall.initial,List.all_cons,List.all_nil,
      Regs.eval_get,a2,a8,a9,a18,a22,Value.eval,Bool.and_eq_true,checkWord_eq]
    decide +kernel
  · change (c.model.regs.eval e).get 19 = _
    rw [Regs.eval_get,a19,Value.eval,init,i.address]
    change applyWord (· + ·) 0 pa = pa
    rw [applyWord_eq]
    exact BitVec.zero_add _
  · have hit : (Span.mk initStackPA initStackSize (fun _ => 0)).covers ParseCall.nonePA 8 = true :=
      by decide +kernel
    rw [memory,parts,Node.Cpus.memory,Allocation.head_word (s := Span.mk initStackPA initStackSize (Split.upper u)) hit]
    have v := mem.lookup (p := 0xc000+0x3ef0) (n := 8) empty
    rw [trunc8] at v
    simp only [Span.read,Span.offset,
      show ParseCall.nonePA.toNat - initStackPA.toNat = 0x3ef0 by decide +kernel]
    rw [Split.read_upper]
    exact v

/-- Apply any verified prefix of the argument parser to the actual boot
frame. The endpoint can be a successful return or a diagnostic branch. -/
theorem runTo {c : Cut} (h : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (exec : @Cut.advance Stack.Window.whole (data img dt) (start dt) n = some c) :
    ∃ e u, program.run i.config.ram KA.nodeFind (i.commonStart img) n =
      some (c.pc,c.model.atFrame e u (memory i img)) ∧
      e.regs = inputRegs pa dt (seed pa) ∧ Match e u c.model.cells := by
  let f := seed pa
  let st := Find.stack img pa dt (Input.atChosen pa dt f)
  obtain ⟨e,base,init⟩ := environment i (j := 0) mapped (Nat.zero_le _) rfl (inputRegs pa dt f)
  have pos : e.base = Rust.linearVA pa := by rw [base,location]; simp
  have acc := backing i h ok mapped pos
  letI : Stack.Window := .whole
  have path := Cut.correct exec
  rw [start,Cut.thaw] at path
  obtain ⟨u,run,mem,_⟩ := acc.run_eq (stack (below img) img f pos) path
  have input : (initial dt).atFrame e (Split.join (below img) st) (memory i img) = i.commonStart img := by
    rw [Model.atFrame,memory,Split.lower_join,Split.upper_join,regs pa dt f init,init,i.commonStart_eq img 0]
    rfl
  rw [input] at run
  exact ⟨_,_,run,init,mem⟩

theorem execute (h : Geometry.Suitable i.config allowHigh) (ok : i.tailOK img = true)
    (mapped : pa.toNat + dt.size ≤ 2^39)
    (trace : Verified img dt n) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart img) n =
        some (M0.Args.returnPC,t) ∧ Parser.Start i.config t ∧
      Word t.mem (globalPA+16) 8 (Input.record pa dt 2) ∧
      Word t.mem CollectStart.offsetPA 8 KA.linked.offset ∧
      ∃ st, t.mem = memory i img st := by
  obtain ⟨c,exec,final⟩ := trace
  obtain ⟨e,u,run,init,mem⟩ := runTo i h ok mapped exec
  rw [final.1] at run
  have start' := result i (img := img) h final init mem
  have src := source i img h u
  exact ⟨_,run,start',src.record,src.loaded,u,rfl⟩

end Args

end M0.Runtime.Reloc
