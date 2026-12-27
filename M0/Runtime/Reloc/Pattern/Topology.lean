import M0.Runtime.Reloc.Pattern.Topology.Loop

/-! A bounded scan proposes the names under cpu-map/cluster0. Its
result is untrusted. A successful check implies the original guarded
child call for any proposed list of forms. -/
namespace M0.Runtime.Reloc.Pattern.Topology
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

def scan (dt : File) (pos : Nat) : Nat → List Form
  | 0 => []
  | n+1 =>
    if Node.Property.token dt pos = 1 then
      let i := Fdt.word dt 8 + pos + 8
      let form := if dt.byte (i+1) = 0 then Form.one else
        if dt.byte (i+2) = 0 then Form.two else Form.three
      form :: scan dt (pos+32) n
    else []

def plan (dt : File) (s : Child.Step) :=
  scan dt (s.pos+28) ((dt.size - (Fdt.word dt 8 + s.pos+28)) / 32)

def candidate (dt : File) (s : Child.Step) : Child.Step :=
  let fs := plan dt s
  {s with stop := s.pos + 36 + 32 * fs.length, blocks := total true fs}

def check (img : Image) (dt : File) (s : Child.Step) (fs : List Form) : Bool :=
  match bindAt dt s true s.pos with
  | none => false
  | some p => s.blocks == total true fs && decide (Initial p dt s) &&
      loop img dt s true s.pos p fs

theorem check_ok {img : Image} {dt : File} {s : Child.Step} {fs : List Form}
    (ok : check img dt s fs = true) : Family.child img dt frame s = true := by
  unfold check at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨blocks,ini⟩,walk⟩ := ok
  obtain ⟨u,steps,ans⟩ := loop_ok walk
  simp only [pc,input,ite_true,atStart ini,data] at steps
  rw [Family.child,blocks,steps]
  exact Bool.and_eq_true_iff.mpr ⟨by simp,decide_eq_true ans⟩

def fits (img : Image) (dt : File) (first : Bool) (s : Child.Step) :=
  !first && s.length == 7 && check img dt s (plan dt s)

theorem child_ok {img : Image} {dt : File} {first : Bool} {s : Child.Step}
    (ok : fits img dt first s = true) : Family.child img dt (Child.counting first) s = true := by
  simp only [fits,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨rfl,_⟩,h⟩ := ok
  exact check_ok h

end M0.Runtime.Reloc.Pattern.Topology
