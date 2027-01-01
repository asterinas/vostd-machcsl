import M0.Certificates.Family.Queries.FindNext.Ordinary.Rewind

/-! A sibling whose bare stem differs from the linked query reaches
skip_current_node. The name scan, both comparisons and all iterator calls
are linked by their contracts. No observation template covers the name. -/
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

def firstPC := rv_pc% KA.nodeFind [77]

private theorem prepare (h : Start s w j (limit-j))
    (src : SkipTail.Source d dt) (area : Area d w) (key : Basic d w mask)
    (label : SkipReturn.Label dt mask j limit name)
    (room : SkipReturn.body j name + 4 ≤ limit) (size : limit ≤ dt.size)
    (text : SkipEnter.Validate.Text mask d (j+4) name.length) :
    ∃ n t, Family.run mask d firstPC s n = some (splitPC,t) ∧
      Splitting t w j (limit-j) name.length ∧ Kept w s.cells t.cells := by
  have small := src.small
  have widthBound : width name.length ≤ limit-j-4 := by
    unfold SkipReturn.body at room
    unfold width
    omega
  obtain ⟨a,read,ok,same⟩ := scan src label room size h
  obtain ⟨n,b,checked,b1,h1⟩ := validate ok area text
  obtain ⟨c,sized,b2,h2⟩ := sizeName (mask:=mask) b1 area widthBound (by omega)
  obtain ⟨e,planned,b3,h3⟩ := plan (d:=d) (mask:=mask) b2 widthBound (by omega)
  obtain ⟨f,updated,b4,h4⟩ := store (mask:=mask) b3 area key.short
  have short := text.small
  obtain ⟨g,test,b5,h5⟩ := query b4 key short
  obtain ⟨v,chooseAt,b6,h6⟩ := choose (mask:=mask) b5 area
  obtain ⟨m,t,compared,out,h7⟩ := full b6 key text
  refine ⟨(2*name.length+1)+(n+(2+((2*w.key.width.toNat+1+1)+(2+m)+1+1))),t,?_,out,?_⟩
  · unfold firstPC
    rw [run_split,read,Option.bind_some,run_split,checked,Option.bind_some,
      run_split,sized,Option.bind_some,Family.run,planned,Option.bind_some,Family.run,updated,Option.bind_some,
      run_split,test,Option.bind_some,run_split,chooseAt,Option.bind_some]
    exact compared
  rw [same] at h1
  rw [h3] at h4
  rw [h5] at h6
  rw [h7]
  exact ((h1.trans h2).trans h4).trans h6

/-- The latest decoded subtree supplies the name, bounds and mask
coverage. A caller may reuse a spelling-independent static prologue. -/
theorem execute (h : Start s w j (limit-j)) (sep : Separate s.cells)
    (src : SkipTail.Source d dt) (space : Space d w) (key : Basic d w mask)
    (label : SkipReturn.Label dt mask j limit name) (room : SkipReturn.body j name + 4 ≤ limit)
    (size : limit ≤ dt.size) (small : limit ≤ 2^32)
    (text : SkipEnter.Validate.Text mask d (j+4) name.length)
    (scanner : Scanner mask d w j name.length)
    (no : mismatch d w j (segment d j name.length) = true) :
    ∃ n t, Family.run mask d firstPC s n = some (KA.skipNode,t) ∧
      Restored t w j limit ∧ Kept w s.cells t.cells := by
  obtain ⟨n,a,pre,act,kept⟩ := prepare h src space.toArea key label room size text
  have clean : Separate a.cells := by
    obtain ⟨u,same,ok⟩ := (Extends.ident (s:=s) sep).run pre
    rw [pre] at same
    cases same
    exact ok.sep
  obtain ⟨m,b,call,ret,keep⟩ := divide act space clean text scanner
  obtain ⟨u,start,chooses,cs⟩ := pick (mask:=mask) (d:=d) ret
    (by unfold SkipReturn.body at room;omega)
  obtain ⟨k,v,path,live,eq⟩ := reject chooses key text (segment_le _ _ _) no
  have saved : Slot v.cells (bp w+48) (.lit (addr (limit-j))) := by
    rw [eq,cs];exact ret.info.saved
  obtain ⟨t,go,out,stable⟩ := restore (mask:=mask) live space.toArea saved
  refine ⟨n+(m+(2+(k+1))),t,?_,out,?_⟩
  · rw [run_split,pre,Option.bind_some,run_split,call,Option.bind_some,run_split,start,
      Option.bind_some,run_split,path,Option.bind_some,Family.run,go]
    rfl
  rw [eq,cs] at stable
  exact (kept.trans keep).trans stable

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
