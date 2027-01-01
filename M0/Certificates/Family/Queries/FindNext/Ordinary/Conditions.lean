import M0.Certificates.Family.Queries.FindNext.Ordinary.Proof
import M0.Certificates.Family.Queries.FindNext.Ordinary.Matching
import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Link

/-! Executable guards for the reusable comparison. The spelling, placement
and byte length come from this DTB. Only the query lives in the ELF. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

def machine (x : Template) (img : Image) (dt : File) (reserve : Bool) :=
  guarded (comparison img dt reserve) x.frame.stack x.frame.cursor x.frame.out

def staticData (x : Template) : Data := ⟨fun _ => 0,0,fun _ => 0,x.write,fun _ _ => none⟩

variable {x : Template} {reserve : Bool}

theorem instantiate (space : Space (staticData x) x.frame) :
    Space (machine x img dt reserve) x.frame :=
  ⟨⟨⟨space.utf.spill,space.utf.off,space.utf.tag,space.utf.ptr,space.utf.size,
      space.utf.before,space.utf.ordered,space.utf.tail,space.utf.clear⟩,
    space.spill,space.word,space.flag,space.flags,space.off,space.upper,space.under,
    space.before,space.ordered,space.ptr,space.left⟩,space.mark,space.fst,space.snd,space.adjacent⟩

def checks (w : Window) (d : Data) (dt : File) (mask : Mask) (j limit : Nat) : Bool :=
  match Fdt.cstr dt (j+4) (limit-(j+4)) with
  | none => false
  | some name =>
    decide (0 < name.length ∧ (name.length ≤ 15 ∨
      Early.read d.ro (roOffset Memchr.biasVA) 8 = Memchr.bias) ∧
      SkipReturn.body j name + 4 ≤ limit ∧
      limit ≤ dt.size ∧ dt.size < 2^64 ∧ limit ≤ 2^32 ∧
      Early.read d.ro (roOffset FdtKeys.mask) 8 = Ascii.mask ∧
      mask.outside (j+4) (name.length+1) ∧
      ∀ i : Fin name.length, (Dtb.byte dt (j+4 + i.val)).toNat < 128) &&
      basic d w mask && !Fdt.Format.Library.matchesName (queryName d w) name

theorem compareChecked (ok : checks x.frame (machine x img dt true) dt mask j limit = true)
    (space : Space (staticData x) x.frame) (ready : Start s x.frame j (limit-j))
    (sep : Separate s.cells) (reserve : Bool) :
    ∃ n t, Family.run mask (machine x img dt reserve) firstPC s n = some (KA.skipNode,t) ∧
      Restored t x.frame j limit ∧ Kept x.frame s.cells t.cells := by
  let q := machine x img dt reserve
  have valid : checks x.frame q dt mask j limit = true := ok
  unfold checks at valid
  split at valid
  · contradiction
  rename_i nm hit
  obtain ⟨bounds,no⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨room,bare⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨pos,scan,ok,size,small,low,ro,clear,ascii⟩ := of_decide_eq_true room
  have source : SkipTail.Source q dt := ⟨rfl,rfl,small⟩
  have label : SkipReturn.Label dt mask j limit nm := ⟨hit,ascii,clear⟩
  have text := label.text source ro ok size
  have smallName : nm.length < 2^64 := by have := text.inside;have := source.size;omega
  have key := basic_sound bare
  exact execute ready sep source (instantiate space) key label ok size low text
    (Memchr.scanner text pos scan) ((mismatch_eq key source.text hit smallName).trans no)

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
