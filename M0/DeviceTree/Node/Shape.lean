import M0.DeviceTree.Node.RootNames

/-! Computable sufficient conditions on root properties. The short
case reads the DTB alone. The general case can also inspect one ELF
constant on the wide UTF-8 path. Structural bounds and NUL termination
come from Input.decoded. Neither case inspects machine execution. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay Iris
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

def shortName (key : Fdt.Name) : Bool := key.length < 16 && key.all (· < 128)

def scanKeys (accept : Fdt.Name → Bool) (dt : File) (j : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    if token dt j == 1 then true
    else token dt j == 3 && (lookup dt (keyOff dt j)).any accept &&
      scanKeys accept dt (afterItem dt j) n

def toChild := scanKeys shortName

def rootShape (dt : File) : Bool :=
  Fdt.word dt (Fdt.word dt 8) == 1 && toChild dt 8 (Fdt.word dt 36 / 4)

theorem scanKeys_ok {accept : Fdt.Name → Bool} {dt : File} {j n : Nat}
    (ok : scanKeys accept dt j n = true) :
    (∀ k, Group dt j k → token dt k = 1) ∧
    (∀ pos key, Reaches dt j pos → Item dt pos key → accept key = true) := by
  induction n generalizing j with
  | zero => contradiction
  | succ n ih =>
    rw [scanKeys] at ok
    split at ok
    · rename_i beginNode
      have h := beq_iff_eq.mp beginNode
      constructor
      · intro k g
        cases g with
        | stop => exact h
        | step item _ => have := item.tag; omega
      intro pos key reach item
      cases reach with
      | here => have := item.tag; omega
      | step head _ => have := head.tag; omega
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨tag,name⟩,t⟩ := ok
    obtain ⟨last,all⟩ := ih t
    constructor
    · intro k g
      cases g with
      | stop _ v => omega
      | step _ tail => exact last k tail
    intro pos key reach item
    cases reach with
    | here =>
      rw [item.valid] at name
      exact name
    | step _ tail => exact all _ _ tail item

theorem toChild_ok {dt : File} {j n : Nat} (ok : toChild dt j n = true) :
    (∀ k, Group dt j k → token dt k = 1) ∧
    (∀ pos key, Reaches dt j pos → Item dt pos key → Name.ShortAscii key) := by
  obtain ⟨last,all⟩ := scanKeys_ok ok
  refine ⟨last,?_⟩
  intro pos key reach item
  simpa [shortName, Name.ShortAscii, List.all_eq_true] using all pos key reach item

theorem rootShape_ok {dt : File} (ok : rootShape dt = true) :
    NoLeadingNop dt ∧ HasChild dt ∧ ShortKeys dt := by
  simp only [rootShape, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨by unfold NoLeadingNop; omega, toChild_ok ok.2⟩

def accepts (img : Image) (key : Fdt.Name) : Bool :=
  key.all (· < 128) && (key.length < 16 || read (roBytes img) Ascii.maskOffset 8 == Ascii.mask)

def supportedRoot (img : Image) (dt : File) : Bool :=
  Fdt.word dt (Fdt.word dt 8) == 1 && scanKeys (accepts img) dt 8 (Fdt.word dt 36 / 4)

theorem supportedRoot_ok {img : Image} {dt : File} (ok : supportedRoot img dt = true) :
    NoLeadingNop dt ∧ HasChild dt ∧ SupportedKeys img dt := by
  simp only [supportedRoot, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨last,all⟩ := scanKeys_ok ok.2
  refine ⟨by unfold NoLeadingNop; omega,last,?_⟩
  intro pos key reach item
  have valid := all pos key reach item
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at valid
  exact ⟨valid.1,fun long => valid.2.resolve_left (Nat.not_lt.mpr long)⟩

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts) {img : Image}
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx] [Reset.StubWindow]

theorem bootChild (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config) (shape : rootShape dt = true) :
    ∃ pos blocks, Group dt 8 pos ∧ token dt pos = 1 ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.nodeFind (blocks+4)) := by
  obtain ⟨hn,child,short⟩ := rootShape_ok shape
  exact bootDescent i k a args linked fits space hn child short

theorem bootSupported (a : Reset.Args) (args : i.Stub k a) (linked : Linked img)
    (fits : img.fits i.config = true) (space : room i.config) (shape : supportedRoot img dt = true) :
    ∃ pos blocks, Group dt 8 pos ∧ token dt pos = 1 ∧
      i.bootTo k a img (i.segmentPoint (GF := GF) k img KA.nodeFind (blocks+4)) := by
  obtain ⟨hn,child,keys⟩ := supportedRoot_ok shape
  exact bootAscii i k a args linked fits space hn child keys

end M0.Runtime.Node.Property
