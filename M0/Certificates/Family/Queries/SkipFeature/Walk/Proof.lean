import M0.Certificates.Family.Queries.SkipFeature.Walk.Name
import M0.Certificates.Family.Queries.SkipFeature.Walk.Validate
import M0.Certificates.Family.Queries.SkipFeature.Walk.Padding
import M0.Certificates.Family.Queries.SkipFeature.Walk.Invoke

/-! Compose the complete child-name path and the recursive skip contract.
The parent cursor, call arguments, stack footprint and return PC are
derived from the iterator input. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open SkipEnter.Function (Tree Result)

theorem enter (src : Source d dt) (ro : SkipReturn.MaskLiteral d)
    (space : Space f d) (small : dt.size < 2^32) (size : limit ≤ dt.size)
    (h : Input f s j (limit-j)) (label : Label dt mask j limit key)
    (room : body j key + 4 ≤ limit) :
    ∃ n t, Family.run mask d opened s n = some (KA.skipNode,t) ∧
      Call f t j (limit-(j+4)) key.length := by
  have name := label.name room size
  have text := SkipReturn.Label.text src ro label room size
  have width := src.small
  unfold body at room
  have pos : j+4 < 2^32 := by omega
  have len : limit-j = limit-(j+4)+4 := by omega
  rw [len] at h
  obtain ⟨u,pre,args⟩ := beginName (mask:=mask) h space (by omega)
  obtain ⟨m,v,read,found⟩ := scan args src name
  obtain ⟨k,w,check,valid⟩ := validate found space pos text
  obtain ⟨l,z,padding,ready⟩ := align (mask:=mask) (d:=d) valid pos (by omega) (by omega)
  obtain ⟨t,call,out⟩ := dispatch (mask:=mask) ready space
  refine ⟨2+m+k+l+1,t,?_,out⟩
  rw [run_split,run_split,run_split,run_split,pre,Option.bind_some,read,
    Option.bind_some,check,Option.bind_some,padding,Option.bind_some,Family.run,call];rfl

/-- The invocation starts at the cursor selected by the parent iterator.
It returns with the shared cursor *after* this child. -/
def Returned (f : Frame) (t : Model) (j limit stop n : Nat) :=
  ∃ u, Call f u j (limit-(j+4)) n ∧
    Result u t (SkipReturn.lower f.sp) f.cur resume limit stop

theorem Frame.cursor (f : Frame) : f.cur = Stack.addr (f.top+200) := Stack.plus f.top 200

private theorem capacity {depth : Nat} (ok : f.valid)
    (room : 80*(depth+1)+192 ≤ f.top) (img : Image) (dt : File) :
    let d := f.data img dt
    SkipEnter.Function.Capacity d (SkipReturn.lower f.sp) f.cur depth ∧
    SkipEnter.Properties.Storage d (SkipReturn.lower f.sp) f.cur ∧
    SkipEnter.Properties.Frames d f.cur (SkipReturn.lower f.sp) depth := by
  obtain ⟨al,_,hi,_⟩ := ok
  rw [f.cursor]
  apply SkipEnter.Properties.capacitySplit _ al (by omega) room (by omega) (by omega)
  intro i allowed
  change f.write i = true
  rw [Frame.write,Bool.or_eq_true]
  exact .inl (decide_eq_true allowed)

theorem run {depth : Nat} (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (small : dt.size < 2^32) (size : limit ≤ dt.size) (ok : f.valid)
    (h : Input f s j (limit-j)) (tree : Tree dt mask limit j stop depth key true)
    (room : 80*(depth+1)+192 ≤ f.top) :
    ∃ n t, Family.run mask (f.data img dt) opened s n = some (resume,t) ∧
      Returned f t j limit stop key.length := by
  have source : Source (f.data img dt) dt := ⟨rfl,rfl,by omega⟩
  have desc : SkipProperty.Descriptor (f.data img dt) dt := by
    have old := SkipProperty.argsDescriptor img dt
    exact ⟨old.text,old.size,old.beginAt,old.bytes⟩
  have inside : body j key + 4 ≤ limit := by
    obtain ⟨_,items,children⟩ := tree.contents
    have := items.bound
    have := children.bounds
    omega
  obtain ⟨n,u,path,call⟩ := enter source ro (Frame.space ok img dt) small size h tree.name inside
  obtain ⟨cap,localSpace,frames⟩ := capacity ok room img dt
  have args : SkipEnter.Function.Input u (SkipReturn.lower f.sp) f.cur resume j limit := by
    refine ⟨by rw [SkipReturn.lower_add];exact call.stack,call.arg,call.ret,?_,?_⟩
    · rw [show f.cur+(0:PAddr) = f.cur from BitVec.add_zero _]
      exact call.pos.ptr
    unfold body at inside
    rw [Frame.cur,BitVec.add_assoc,show (200:PAddr)+8 = 208 by decide,
      show limit-j = limit-(j+4)+4 by omega]
    exact call.pos.left
  obtain ⟨m,t,skip,result⟩ := SkipEnter.Properties.run source ro desc size (by omega)
    cap args call.dt tree localSpace frames
  refine ⟨n+m,t,?_,⟨u,call,result⟩⟩
  rw [run_split,path,Option.bind_some]
  exact skip

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
