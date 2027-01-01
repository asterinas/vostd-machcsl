import M0.Certificates.Family.Queries.FindNext.Ordinary.Init
import M0.Certificates.Family.Queries.FindNext.Ordinary.Short
import M0.Certificates.Family.Queries.FindNext.Ordinary.Unit
import M0.Certificates.Family.Queries.FindNext.Ordinary.Plain
import M0.Certificates.Family.Queries.FindNext.Ordinary.Return

/-! A complete split-on-'@' contract for the actual instruction sequence.
The caller retains its old length, key words, flag and thirteen saved registers. -/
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

def Scanner (mask : Mask) (d : Data) (w : Window) (j size : Nat) :=
  ∀ {s r}, Seeking s r w j size →
    ∃ n t, Family.run mask d (dispatch size) s n = some (atMarker (marker d j size),t) ∧
      Located t r w j size (marker d j size) ∧ t.cells = s.cells

theorem inlineScanner (name : SkipEnter.Validate.Text mask d (j+4) size)
    (pos : 0 < size) (small : size ≤ 15) : Scanner mask d w j size :=
  fun h => short h pos small name

private theorem finish (h : Located s r w j size (marker d j size))
    (space : Space d w) (name : SkipEnter.Validate.Text mask d (j+4) size) :
    ∃ n t, Family.run mask d (atMarker (marker d j size)) s n = some (release,t) ∧
      Done t r w j (segment d j size) ∧ Still w s.cells t.cells := by
  unfold segment
  cases eq : marker d j size with
  | none =>
    rw [eq] at h
    obtain ⟨t,run,ok,keep⟩ := plain (mask:=mask) h space
    exact ⟨1,t,by rw [Family.run,run];rfl,ok,keep⟩
  | some k =>
    rw [eq] at h
    obtain ⟨lt,hit⟩ := marked eq
    exact ⟨8,unit h space name lt hit⟩

theorem divide (h : Splitting s w j len size) (space : Space d w)
    (sep : Separate s.cells) (name : SkipEnter.Validate.Text mask d (j+4) size)
    (scanner : Scanner mask d w j size) :
    ∃ n t, Family.run mask d splitPC s n = some (splitRet,t) ∧
      Returned t w j len size (segment d j size) ∧ Kept w s.cells t.cells := by
  have bound := name.inside
  have small := name.small
  obtain ⟨a,start,args,live,flag,ini⟩ := init (mask:=mask) h space.toArea sep
  obtain ⟨b,first,stack,saved⟩ := push (mask:=mask) args space
  obtain ⟨c,left,ok,b1⟩ := bounds (mask:=mask) stack space.toArea
  obtain ⟨e,del,ready,b2⟩ := delimiter (mask:=mask) ok space
  obtain ⟨f,dispatchAt,seek,b3⟩ := dispatchName (mask:=mask) (d:=d) ready (by omega)
  obtain ⟨n,u,scan,loc,b4⟩ := scanner seek
  obtain ⟨m,v,branch,done,kept⟩ := finish loc space name
  rw [b4,b3,b2,b1] at kept
  have stable := (ini.trans saved).trans kept
  have final := stable.info space.toArea done.saved.separate h.info
  obtain ⟨t,tail,result,eq⟩ := pop (mask:=mask) args live flag done space.toArea final
  refine ⟨n+(m+1)+1+1+1+1+1,t,?_,result,?_⟩
  · rw [Family.run,start,Option.bind_some,Family.run,first,Option.bind_some,
      Family.run,left,Option.bind_some,Family.run,del,Option.bind_some,Family.run,dispatchAt,
      Option.bind_some,run_split,scan,Option.bind_some,run_split,branch,Option.bind_some,Family.run,tail]
    rfl
  rw [eq]
  exact stable.kept space.toArea done.saved.separate

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
