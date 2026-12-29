import M0.Certificates.Family.Configure

/-! Describe the hardware by CPU ordinal, without exposing DTB addresses
to the caller. The table is checked once against the source. Its fields
record where to write the clock, register cells and status strings. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature Feature.Canonical

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

structure Hardware where
  ram : RamBank
  timebase : BitVec 32
  hartId : Nat → BitVec 32
  enabled : Nat → Bool

/-- The file contains exactly the slots of the chosen template. Disabled
slots do not contribute a physical ID to the ordered resource list. -/
def Hardware.resources (hw : Hardware) (n : Nat) : Resources :=
  ⟨hw.ram,((List.range n).filter hw.enabled).map (fun i => (hw.hartId i).toNat)⟩

/-- The two big-endian values have independent widths. Encoding is
lossless exactly when each fits its own field. -/
def Hardware.encodable (hw : Hardware) (w : Fdt.Widths) : Prop :=
  hw.ram.base < 256^w.address.bytes ∧ hw.ram.size < 256^w.size.bytes

instance (hw : Hardware) (w : Fdt.Widths) : Decidable (hw.encodable w) := by
  unfold Hardware.encodable
  infer_instance

structure CpuRow (src : File) where
  status : Nat
  reg : WordField src

structure CpuTable (src : File) where
  clock : WordField src
  rows : List (CpuRow src)

namespace CpuTable

variable {src : File} (t : CpuTable src)

def read (src : File) : Option (CpuTable src) := do
  let clock ← timebaseField src
  let rows ← (List.range (offsets src).length).mapM fun i => do
    let s ← Slot.find src i
    return CpuRow.mk (Census.position s.node) s.regField
  return ⟨clock,rows⟩

/-- Ordinals are relative to all CPU nodes, including disabled slots. -/
def index (src : File) (pos : Nat) := (offsets src).idxOf pos

def settings (hw : Hardware) : List (Setting src) :=
  (t.clock,hw.timebase) :: t.rows.map fun r => (r.reg,hw.hartId (index src r.status))

def select (src : File) (hw : Hardware) (i : Nat) := hw.enabled (index src i)

def file (hw : Hardware) := configure src hw.ram (t.settings hw) (select src hw)

def words := t.clock :: t.rows.map CpuRow.reg

def key (n : Fdt.Node) : Nat × Nat :=
  (Census.position n,(regSlot ((n.get "reg").getD default)).start)

def binds (tree : Fdt.Tree) :=
  Fdt.widths src tree.root == some (Fdt.memoryWidths src) &&
  ((scanMask src).fixed tree.cpus "#address-cells" &&
    Fdt.cpuCells src tree.children (Fdt.cell src tree.cpus "#address-cells")) &&
  ((scanMask src).fixed tree.cpus "#size-cells" && Fdt.cell src tree.cpus "#size-cells" == some 0) &&
  (tree.memory.get "reg").any (fun p => p.off == (bank src).start && p.len == (Fdt.memoryWidths src).length) &&
  (tree.cpus.get "timebase-frequency").any (fun p => p.off == t.clock.off && p.len == 4) &&
  (tree.children.filter (·.named "cpu")).map key == t.rows.map (fun r => (r.status,r.reg.off))

/-- These conditions depend only on the template and field locations.
The parser and instruction checks come separately from Uniform. -/
def Valid : Prop :=
  Editable src ∧
  (Fdt.parse src).any t.binds = true ∧
  t.rows.map (fun r => index src r.status) = List.range t.rows.length ∧
  Census.clear (rounds src (offsets src)) (bank src).start (Fdt.memoryWidths src).length = true ∧
  (∀ w ∈ t.words, (bank src).outside w.off 4 ∧
    Census.clear (rounds src (offsets src)) w.off 4 = true) ∧
  t.words.Pairwise (fun x y => x.off + 4 ≤ y.off ∨ y.off + 4 ≤ x.off)

instance : Decidable t.Valid := by unfold Valid; infer_instance

variable (hw : Hardware)

theorem fieldList : (t.settings hw).map Prod.fst = t.words := by
  simp [settings,words,Function.comp_def]

theorem disjoint (ok : t.Valid) : Setting.Disjoint (t.settings hw) := by
  constructor
  · intro x hx
    have mem := List.mem_map_of_mem (f := Prod.fst) hx
    rw [t.fieldList hw] at mem
    exact (ok.2.2.2.2.1 _ mem).1
  · have pairs := ok.2.2.2.2.2
    rw [← t.fieldList hw,List.pairwise_map] at pairs
    exact pairs

theorem size (ok : t.Valid) : (t.file hw).size = src.size := by
  obtain ⟨_,lo,hi,order⟩ := ok.1
  rw [file,configure,edit_eq _ _ src]
  exact (unchanged _ (Setting.agreement hw.ram (t.settings hw) lo hi true) (slots order)).size

theorem word (ok : t.Valid) {x : Setting src} (mem : x ∈ t.settings hw) :
    Fdt.word (t.file hw) x.1.off = x.2.toNat := by
  have f := List.mem_map_of_mem (f := Prod.fst) mem
  rw [t.fieldList hw] at f
  rw [file,configure,edit_eq _ _ src,← Setting.read hw.ram _ ok.1.1 (t.disjoint hw ok) x mem]
  exact Edit.be_eq fun _ hj => Census.bytes _ (ok.2.2.2.2.1 _ f).2 hj

theorem ram (ok : t.Valid) (fits : hw.encodable (Fdt.memoryWidths src)) :
    Fdt.be (t.file hw) (bank src).start (Fdt.memoryWidths src).address.bytes = hw.ram.base ∧
    Fdt.be (t.file hw) ((bank src).start + (Fdt.memoryWidths src).address.bytes)
      (Fdt.memoryWidths src).size.bytes = hw.ram.size := by
  obtain ⟨a,b⟩ := Setting.readBank hw.ram _ ok.1.1 ok.1.2.2.1
    (t.disjoint hw ok) fits.1 fits.2
  rw [file,configure,edit_eq _ _ src]
  have same := sameBankBytes (src := Setting.applyAll hw.ram (t.settings hw))
    (dt := assign (select src hw) (Setting.applyAll hw.ram (t.settings hw))
      (rounds src (offsets src))) (pos := (bank src).start) (Fdt.memoryWidths src)
    (fun _ hj => Census.bytes _ ok.2.2.2.1 hj)
  exact ⟨same.1.trans a,same.2.trans b⟩

theorem compatible {img : Image} (u : Uniform img src) (ok : t.Valid) :
    Raw.compatible src (t.file hw) = true := u.configured ok.1 _ _ _

theorem enabled {img : Image} (u : Uniform img src) (ok : t.Valid)
    {i : Nat} (hi : i ∈ offsets src) :
    Raw.on (t.file hw) i = hw.enabled (index src i) := by
  obtain ⟨hs,lo,limit,order⟩ := ok.1
  have a := Setting.agreement hw.ram (t.settings hw) lo limit true
  have bounds : Feature.Slots src (rounds src (offsets src)) := slots order
  have sample := u.samples i hi (select src hw i)
  rw [← positions_rounds src (offsets src)] at hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  have eq := readback (select src hw) a hs (Setting.packed hw.ram _ hs) bounds r hr
  simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at eq
  rw [Census.stringEq eq] at sample
  rw [file,configure,edit_eq _ _ src,Raw.on,sample]
  unfold select
  cases hw.enabled (index src r.pos) <;> rfl

end CpuTable
end M0.Runtime.Reloc.Family
