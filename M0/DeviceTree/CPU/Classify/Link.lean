import M0.DeviceTree.CPU.Classify.Proof
import M0.DeviceTree.Parser.Bytes
import M0.Runtime.Processors.Initial

/-! A topology child can occur before, between or after CPUs. Use the
short-name theorem when possible, and check the full split and comparison
for a three-byte stem, an address suffix, or an arbitrarily long name. -/
namespace M0.Runtime.Reloc.Classify
open MachCSL LeanRV64D M0.Early Allocation Allocation.Processors

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def short (dt : File) (pos len : Nat) : Bool :=
  (Fdt.cstr dt pos (len+1)).any fun name =>
    decide (name.length = len ∧ CpuMap.Skippable name)

def topology (img : Image) (dt : File) (pos len : Nat) :=
  short dt pos len || check img dt pos len false

theorem bypass {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    {x : Input machine dt pa fw} {img : Image} {m : Memory} {pos len : Nat}
    {allowHigh : Bool} (f : Files x img m) (p : Plan x.config allowHigh)
    (h : topology img dt pos len = true) :
    CpuMap.Bypass x.config (Node.blob pa dt :: m) (location pa pos) len := by
  rcases Bool.or_eq_true_iff.mp h with yes | yes
  · obtain ⟨name,parsed,ok⟩ := (Option.any_eq_true _ _).mp yes
    obtain ⟨rfl,brief⟩ := of_decide_eq_true ok
    refine ⟨(CpuMap.plain f.reader parsed brief (fun _ => 0)).nonzero brief.1,?_⟩
    intro r i st live ptr ret
    obtain ⟨q,run,post⟩ := CpuMap.fromNode p live ptr (CpuMap.returnedTag f.reader parsed brief ret)
    exact ⟨_,q,run,post.live,post.link,post.out,post.it⟩
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
  refine ⟨f.nonzero (by omega),?_⟩
  intro r i st live ptr ret
  obtain ⟨_,t,run,post,_,_⟩ := execute f yes live ptr ret.len
  obtain ⟨step,kept⟩ := childCall post x.config.ram (Node.Cpus.memory st (Node.blob pa dt :: m))
  exact ⟨_,_,transfer run (first (k := 0) step rfl),kept,rfl,rfl,rfl⟩

end M0.Runtime.Reloc.Classify
