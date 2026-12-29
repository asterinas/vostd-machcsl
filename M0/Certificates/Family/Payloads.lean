import M0.Certificates.Family.Guard

/-! Propose additional editable fields from the structure block.
The independent decoder and instruction checks verify this proposal.
Changing a node name, property key, length or token is never an edit
of the proposed payload. -/
namespace M0.Runtime.Reloc.Family
open MachCSL

namespace Payloads

private inductive Scope where
  | root | memory | chosen | cpus | cpu | device

private def scope (name : Fdt.Name) : List Scope → Scope
  | [] => .root
  | .root::_ =>
    let node := Fdt.Node.mk name []
    if node.named "cpus" then .cpus
    else if node.named "memory" then .memory
    else if node.named "chosen" then .chosen
    else .device
  | .cpus::_ => if (Fdt.Node.mk name []).named "cpu" then .cpu else .device
  | _ => .device

/-- Keep the memory and CPU bindings visible. RAM, hart IDs, timebase
and status have separate checks. An initrd bound with an unsupported
width contributes no value. As for every proposed edit, the guarded
trace still has to prove that it never reads the payload. -/
private def candidate (key : Option Fdt.Name) (len : Nat) : Scope → Bool
  | .root => key == some (Fdt.ascii "model") || key == some (Fdt.ascii "compatible")
  | .chosen => key == some (Fdt.ascii "rng-seed") || key == some (Fdt.ascii "stdout-path") ||
    (len != 4 && len != 8 &&
      (key == some (Fdt.ascii "linux,initrd-start") || key == some (Fdt.ascii "linux,initrd-end")))
  | .memory | .cpus => false
  | .cpu => key == some (Fdt.ascii "phandle") || key == some (Fdt.ascii "compatible") ||
    key == some (Fdt.ascii "riscv,cboz-block-size") || key == some (Fdt.ascii "riscv,cbom-block-size")
  | .device => true

private def walk (dt : File) (h : Fdt.Header) (pos : Nat) (stack : List Scope)
    (holes : List Hole) : Nat → List Hole
  | 0 => []
  | fuel+1 => Id.run do
    if h.stop < pos + 4 then return []
    match Fdt.word dt pos with
    | 1 =>
      let some name := Fdt.cstr dt (pos+4) (h.stop-(pos+4)) | return []
      return walk dt h (Fdt.align4 (pos+5+name.length)) (scope name stack :: stack) holes fuel
    | 2 => return walk dt h (pos+4) stack.tail holes fuel
    | 3 =>
      let s::_ := stack | return []
      let len := Fdt.word dt (pos+4)
      let key := h.strings + Fdt.word dt (pos+8)
      if h.stop < pos+12+len || h.stringsEnd ≤ key then return []
      let add := len != 0 && candidate (Fdt.cstr dt key (h.stringsEnd-key)) len s
      let fields := if add then ⟨pos+12,len⟩::holes else holes
      return walk dt h (Fdt.align4 (pos+12+len)) stack fields fuel
    | 4 => return walk dt h (pos+4) stack holes fuel
    | 9 => return holes.reverse
    | _ => return []

def fields (dt : File) : List Hole :=
  match Fdt.header dt with
  | none => []
  | some h => walk dt h h.start [] [] ((h.stop-h.start)/4)

end Payloads
end M0.Runtime.Reloc.Family
