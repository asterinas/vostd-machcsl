import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Proof

/-! The caller-facing search for all nonempty names. The returned
marker agrees with the same byte-level function as the short inline scan. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j index n size k : Nat} {s t u : Model} {r σ : Regs} {cs : Cells}
  {p a : PAddr} {v : Value}


theorem scanner (text : Text mask d (j+4) size) (pos : 0 < size)
    (image : size ≤ 15 ∨ Early.read d.ro (roOffset biasVA) 8 = bias) :
    Scanner mask d w j size := by
  intro s r h
  by_cases short : size ≤ 15
  · exact inlineScanner text pos short h
  have long : 16 ≤ size := by omega
  have ro := image.resolve_left short
  obtain ⟨t,go,live,cs⟩ := call (mask:=mask) (d:=d) h long
  exact (run live text long ro).step go cs

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
