import M0.Runtime.Transport.Partial
import M0.Runtime.Transport.Probe

/-! A partial DTB certificate can be reused across different files. The
checker receives a list of retained intervals, not an execution trace.
It has to finish using only the bytes of those intervals. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early View

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable [platform : Board] {d e : File} {pa : PAddr} {fw fw' : Nat}
    (i : Input machine d pa fw)

def template (xs : Pieces) (img : Image) (budget : Nat) : Option (Nat × Nat) :=
  let s := i.commonStart img
  let u := restrict xs s
  if valid xs pa d = true ∧ View.separated u.mem ∧ View.separated s.mem then
    probe i.config u budget
  else none

variable {img : Image} {xs : Pieces} {budget n count : Nat}

theorem fromTemplate {other : Board} (j : Input other.hw e pa fw')
    (h : Match (a := platform) (b := other) i j xs)
    (cert : @template platform d pa fw i xs img budget = some (n,count)) :
    @uniform other e pa fw' j img budget = some (n,count) := by
  unfold template at cert
  dsimp only at cert
  split at cert
  · rename_i ok
    have lift := probe_simulation simulation (h.related ok.1 img ok.2.1 ok.2.2) cert
    have cfg : j.config = {i.config with firmwareBytes := fw'} := by
      have ram : i.resources.ram = j.resources.ram := h.bank
      have ids : i.resources.ids.length = j.resources.ids.length := h.count
      unfold config Resources.config
      simp only [ram,ids,h.size]
    unfold uniform
    rw [cfg, probe_firmware]
    exact lift
  contradiction

theorem template_sound (cert : @template platform d pa fw i xs img budget = some (n,count)) :
    i.uniform img budget = some (n,count) :=
  i.fromTemplate (other := platform) (xs := xs) i ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩ cert

theorem template_exact {other : Board} (j : Input other.hw e pa fw')
    (h : Match (a := platform) (b := other) i j xs)
    (cert : @template platform d pa fw i xs img budget = some (n,count))
    (k : Fin j.config.harts) (b : Nat) :
    @checkBoot other e pa fw' j k img b = if n ≤ b then some (n,count) else none :=
  @uniform_exact other e pa fw' j k img budget n count (fromTemplate (platform := platform) (other := other) i j h cert) b

end M0.Runtime.Input
