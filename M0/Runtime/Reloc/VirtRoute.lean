import M0.Runtime.Reloc.Boot

/-! Propose a CPU walk for the QEMU virt node layout. The proposed
offsets, block counts, node kinds and enabled flags are all rechecked
by Route.valid. No theorem trusts the schedule generator. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Child.Route

def cpu (j : Nat) (ok : Bool) : Item :=
  ⟨⟨520,568+400*j,968+400*j,5,1112⟩,.cpu ok⟩

def topology (n : Nat) : Item :=
  let pos := 568+400*n
  ⟨⟨520,pos,pos+(36+32*n),7,188+85*n⟩,.topology⟩

def virt (enabled : List Bool) : Route :=
  let nodes := enabled.zipIdx.map fun (ok,j) => cpu j ok
  ⟨2526,⟨520,568,nodes ++ [topology enabled.length]⟩⟩

def flags (dt : File) : Option (List Bool) := do
  let t ← Fdt.parse dt
  let nodes := t.children.filter (·.named "cpu")
  return nodes.map fun x => (Fdt.hartId dt x).isSome

end Child.Route

/-- Both the number of harts and the low-memory branch condition
can be read from the resource parser independently of the stub. -/
def lowBank (dt : File) (harts : Nat) : Bool :=
  match discover dt with
  | some r => r.ids.length == harts && decide (r.ram.limit < 2^32)
  | none => false

theorem lowBank_ok {dt : File} {pa : PAddr} {fw harts : Nat} {m : MachineConfig}
    (i : Input m dt pa fw) (h : lowBank dt harts = true) :
    i.config.harts = harts ∧ i.config.ram.limit < 2^32 := by
  simp only [lowBank,i.decoded,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact h

end M0.Runtime.Reloc
