import M0.Certificates.Family.Queries.Chosen

/-! Root nodes between the CPU map and the chosen node. Reuse the
compiled walk for known inputs. For a changed layout, execute each
node transition and use the property proof on its own field list. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL Pattern

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

variable [w : Stack.Window] {dt : File} {d : Data} {n m : Nat}

/-- A proof may consume only a prefix of the current stack. The
additional facts are checked for separation and all surviving facts
are retained, in order. -/
def Plan.withFrame {u : Nat → Bool} (a : Checked w u n) (p : Params)
    (sub : Frame.Allows d u) : Plan dt d n where
  apply c :=
    let s := a.piece
    let ys := c.cells.drop s.initial.cells.length
    if ISA.same c (Sweep.append (s.initial.cut p) ys) &&
        Frame.covers u (s.initial.cut p).cells (s.final.cut p).cells ys &&
        s.accepts p (scanMask dt) {d with writable := u}
    then some (Sweep.append (s.final.cut p) (ys.filter (Frame.outside u)))
    else none
  sound := by
    intro c t hit
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i h
    obtain ⟨part,obs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨start,cover⟩ := Bool.and_eq_true_iff.mp part
    cases hit
    exact (congrArg (fun c => Family.advance (scanMask dt) d c n) (ISA.same_eq start)).trans
      (Sweep.extend_piece a.code sub cover obs)

/-- Cached and uncached paths prove the same run of the same program. -/
def Plan.cached (a : Checked w d.writable m) (p : Params) (b : Plan dt d n) :
    Plan dt d n where
  apply c :=
    if m = n then ((Plan.fixed (dt := dt) (d := d) a p).apply c) <|> (b.apply c)
    else b.apply c
  sound := by
    intro c t h
    split at h
    · rename_i eq
      cases eq
      cases hit : (Plan.fixed (dt := dt) (d := d) a p).apply c with
      | none =>
        rw [hit] at h
        exact b.sound h
      | some q =>
        rw [hit] at h
        have e : q = t := Option.some.inj h
        exact e ▸ (Plan.fixed (dt := dt) (d := d) a p).sound hit
    exact b.sound h

namespace Root
variable (dt : File) (d : Data)
variable (text : d.text = Dtb.byte dt) (size : d.size = dt.size)

/-- All root searches invoke the same property header and name code.
The caller checks the result of the UTF-8 test before the next token. -/
def fields : (xs : List Key) → Plan dt d (prefixBlocks xs)
  | [] => Segments.direct dt d 0
  | k::ks =>
    let one := (Property.Name.throughNul dt d k.bytes text size).seq
      (Segments.direct dt d (asciiBlocks k.bytes.length (k.pos%8) + 9))
    (one.seq (fields ks)).length (by
      simp only [prefixBlocks,List.map_cons,List.sum_cons,Key.blocks]
      omega)

def device (pass : RootPass) (v : Visit) : Plan dt d (v.blocks pass) :=
  let enter := Segments.direct dt d (v.enter pass)
  let props := fields dt d text size (v.node.fields.map PropertyInfo.key)
  (enter.seq props).seq (Segments.direct dt d v.leave)

def walk (pass : RootPass) :
    (xs : List Visit) → Plan dt d ((xs.map (·.blocks pass)).sum)
  | [] => Segments.direct dt d 0
  | s::xs => (device dt d text size pass s).seq (walk pass xs)

/-- Eighteen blocks close the CPU list. At the final root comparison
each caller uses its own path into the first property of /chosen. -/
def toChosen (pass : RootPass) (x : Names) (tail : Nat)
    (a : Checked w d.writable m) (p : Params) :
    Plan dt d (18 + x.rootBlocks pass + tail) :=
  Plan.cached a p (((Segments.direct dt d 18).seq (walk dt d text size pass x.devices)).seq
    (Segments.direct dt d tail))

end Root
end M0.Runtime.Reloc.Family.Queries
