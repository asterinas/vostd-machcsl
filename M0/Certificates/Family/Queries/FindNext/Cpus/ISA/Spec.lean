import M0.Certificates.Family.Queries.FindNext.Cpus.ISA.Rebind
import M0.DeviceTree.Format.Component

/-! The second /cpus call returns to extension initialization. Its
continuation may use restored registers and both initial mask words. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
open MachCSL M0.Early Success

set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

def site : SiteInfo := ⟨0x3870,0x3b10,Stack.addr 0x3bd0,Cpus.site.key⟩
def saved := Cpus.savedNames.set 13 (.reg 8)
def returned := rv_pc% KA.extensionInit [30]

def data (img : Image) (dt : File) : Data :=
  { Enter.data dt (roBytes img) with writable := fun k => k < 0x3ee8 }

theorem space (img : Image) (dt : File) : RootFields.Space (data img dt) site := by
  check_root_space (simp only [data])

structure Path extends Success.Call

def Path.checked (s : Path) := s.valid site (fun k => k < 0x3ee8)

def Path.accepts (s : Path) (img : Image) (dt : File) (p : Pattern.Params)
    (body fields j : Nat) (target : Cut) : Bool :=
  s.observed site saved (data img dt) Feature.start (scanMask dt) p
    body fields j (Opening.limit dt) &&
  (s.matched.final.pc == returned) && Pattern.ISA.same target (s.matched.final.cut p)

/-- The continuation may start after register substitution for the
actual skipped siblings. Its control flow need not mention those values. -/
def Segment (img : Image) (src : File) (h : Mask) (first target : Cut) (n : Nat) : Prop :=
  ∀ {dt}, Agreement h src dt →
    ∃ r, Feature.Path (Feature.data img dt) first (Substitution.cut r target) n ∧
      r.get 3 = .reg 3

def Prefix (img : Image) (src : File) (target : Cut) (n : Nat) : Prop :=
  Segment img src (scanMask src) Feature.start target n

def accepts (lib : FindNext.Library) (s : Path) (img : Image) (dt : File)
    (target : Cut) (params : File → Nat → Nat → Option Pattern.Params) (fill : Fdt.Format.Fill := .zero) :=
  Fdt.Format.Library.component lib site img dt "cpus" fill params
    (fun p body fields j => s.accepts img dt p body fields j target)

end M0.Runtime.Reloc.Family.Queries.FindNext.Cpus.ISA
