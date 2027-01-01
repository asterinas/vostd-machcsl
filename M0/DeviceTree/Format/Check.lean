import M0.DeviceTree.Format.Envelope
import M0.DeviceTree.Format.Grammar
import M0.DeviceTree.Format.Projection

/-! A check for a precise v17 wire-format profile. The profile has no
CPU, RAM, device inventory or kernel-specific requirements. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

structure Document where
  hdr : Header
  reserved : List Region
  tokens : List Token

inductive Fill where
  | zero
  | opaque

def zeroes (dt : File) (endPos : Nat) : Bool :=
  (List.range (align4 endPos - endPos)).all fun i => dt.byte (endPos + i) == 0

def Token.zeroFill (dt : File) (tok : Token) : Bool :=
  match tok.symbol with
  | .enter name => zeroes dt (tok.pos+5+name.length)
  | .property _ value => zeroes dt (value.off+value.len)
  | _ => true

/-- Opaque padding is a deliberate relaxation for firmware fixtures.
The extents and alignment checks in `read` apply to both modes. -/
def Fill.accept : Fill → File → List Token → Bool
  | .zero,dt,ts => ts.all (Token.zeroFill dt)
  | .opaque,_,_ => true

structure Valid (dt : File) (doc : Document) (fill : Fill := .zero) : Prop where
  head : header dt = some doc.hdr
  layout : envelope dt doc.hdr = true
  reserve : MapAt dt doc.hdr.start (word dt 16) doc.reserved
  bytes : TokenStream dt doc.hdr doc.hdr.start doc.tokens
  syntaxOk : Root doc.tokens
  padding : fill.accept dt doc.tokens = true

/-- Version and length, reservation table, bounded tokens and the
single-root grammar are independent of any boot-query profile. -/
def decode (dt : File) (fill : Fill := .zero) : Option Document := do
  let h ← header dt
  guard (envelope dt h)
  let pos := word dt 16
  let reserved ← regions dt h.start pos ((h.start-pos)/16)
  let tokens ← scan dt h h.start ((h.stop-h.start)/4)
  guard (accepts .initial tokens && fill.accept dt tokens)
  return ⟨h,reserved,tokens⟩

def check (dt : File) (fill : Fill := .zero) : Bool := (decode dt fill).isSome

/-- In-memory placement is a separate input to DTSpec §5.6. -/
def placed (dt : File) (address : Nat) : Bool := address % 8 == 0 && check dt

variable {doc : Document} {fill : Fill}

theorem decode_iff : decode dt fill = some doc ↔ Valid dt doc fill := by
  constructor
  · intro ok
    unfold decode at ok
    obtain ⟨h,head,rest⟩ := Option.bind_eq_some_iff.mp ok
    simp only [guard,pure,bind] at rest
    split at rest
    · rename_i layout
      rw [Option.bind_some] at rest
      obtain ⟨rs,reserve,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨ts,bytes,rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest
      · rename_i grammar
        cases rest
        obtain ⟨shape,pad⟩ := Bool.and_eq_true_iff.mp grammar
        exact ⟨head,layout,regions_iff.mp reserve,scan_iff.mp bytes,root_iff.mp shape,pad⟩
      cases rest
    cases rest
  · intro h
    have reserve := regions_iff.mpr h.reserve
    have bytes := scan_iff.mpr h.bytes
    simp [decode,guard,h.head,h.layout,reserve,bytes,h.syntaxOk.accepted,h.padding]

theorem check_iff : check dt fill = true ↔ ∃ doc, Valid dt doc fill := by
  simp only [check,Option.isSome_iff_exists,decode_iff]

theorem Valid.parse (h : Valid dt doc fill) : Fdt.parse dt = project doc.tokens [] {} :=
  parse_eq h.head h.bytes

theorem Valid.discover (h : Valid dt doc fill) :
    Runtime.discover dt = (project doc.tokens [] {}).bind (resources dt) :=
  discover_eq h.head h.bytes

theorem Valid.unique {other : Document} (h : Valid dt doc fill) (k : Valid dt other fill) :
    doc = other :=
  Option.some.inj ((decode_iff.mpr h).symm.trans (decode_iff.mpr k))

theorem Valid.relax (h : Valid dt doc fill) : Valid dt doc .opaque :=
  {h with padding := rfl}

theorem relax (ok : check dt = true) : check dt .opaque = true := by
  obtain ⟨doc,h⟩ := check_iff.mp ok
  exact check_iff.mpr ⟨doc,h.relax⟩

/-- Any lexical or structural error returns none. Successful projection
remains independent of the DTB supplying the M0 resource binding. -/
def bootResources (dt : File) (fill : Fill := .zero) : Option Resources := do
  let doc ← decode dt fill
  let t ← project doc.tokens [] {}
  resources dt t

theorem bootResources_eq (ok : check dt fill = true) : bootResources dt fill = discover dt := by
  obtain ⟨doc,h⟩ := check_iff.mp ok
  rw [bootResources,decode_iff.mpr h,h.discover]
  rfl

end M0.Runtime.Fdt.Format
