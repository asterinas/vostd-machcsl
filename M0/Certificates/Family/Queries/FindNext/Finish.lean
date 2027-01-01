import M0.Certificates.Family.Queries.FindNext.Root
import M0.Certificates.Family.Queries.FindNext.Never

/-! Link the root-level NOP diagnostic to both machine execution and certificate rejection. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

local instance finishWindow : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

variable {a : SiteInfo} {x : Opening} {lib : Library} {select : Nat → Bool}
  {entry result exit : Cut}

/-- The three visible endpoints are the next-token test, the outer
epilogue after the zero write, and the actual missing /chosen branch. -/
structure Missed (a : SiteInfo) (img : Image) (dt : File) (limit j stop n : Nat)
    (entry result exit : Cut) (mask : Mask := scanMask dt) : Prop where
  test : Inspect a img dt limit j n entry (mask:=mask)
  restore : Cut.advance (searchData img dt) (Reloc.Args.start dt)
    (n + FindTail.blocks j stop) = some result
  pc : result.pc = FindTail.restore
  state : FindTail.Result entry.model result.model a.cursor a.out stop limit
  path : Cut.advance (searchData img dt) (Reloc.Args.start dt)
    (n + FindTail.blocks j stop + 2) = some exit
  handler : exit.pc = failure
  zero : exit.model.regs.get 10 = .lit 0

theorem Library.missing
    (checked : x.checked = true)
    (start : x.accepts a img dt mask = true)
    (hit : lib.scan a img dt mask (Opening.limit dt) (x.first dt) select = some (k,mid,depth))
    (fit : Fits a img dt (Opening.limit dt))
    (frame : FrameOK a (x.boundary a dt).model.cells)
    (write : FindTail.Frame (searchData img dt) a.cursor a.out)
    (tag : SkipTail.Word dt mask (mid+4) 4)
    (tail : SkipTail.Tail dt mask (mid+4+4) stop .child)
    (room : stop+4 ≤ Opening.limit dt) :
    ∃ n t q u, Missed a img dt (Opening.limit dt) (mid+4) stop n t q u mask := by
  have bound := tail.ends.1
  obtain ⟨n,t,test,kept⟩ := Library.inspect checked start hit fit (by omega)
  obtain ⟨q,restore,pc,state⟩ := FindTail.append test.path test.pc (dt:=dt) ⟨rfl,rfl,fit.small⟩
    write test.input tag tail room fit.signed
  obtain ⟨u,steps,zero⟩ := FindNext.missing (mask:=mask) frame kept test.live.stack write.result state
  let d := searchData img dt
  have agree : Family.Compatible mask d d := ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩
  refine ⟨n,t,q,Cut.freeze failure u,test,restore,pc,state,Cut.combine restore ?_,rfl,?_⟩
  · rw [Cut.advance,pc,agree.run_ok steps,Option.map_some]
  rw [Cut.thaw]; exact zero

theorem Missed.rejects (miss : Missed a img dt limit j stop m entry result exit mask) (n : Nat) :
    ¬ Reloc.Args.Verified img dt n := by
  apply Lower.rejects miss.path
  rw [miss.handler]
  kernel_rfl

theorem Missed.branch [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (miss : Missed a img dt limit j stop m entry result exit mask)
    (i : Runtime.Input machine dt pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK img = true) (mapped : pa.toNat + dt.size ≤ 2^39) :
    ∃ t, program.run i.config.ram KA.nodeFind (i.commonStart img) (m + FindTail.blocks j stop + 2) =
      some (failure,t) ∧ t.regs.get 10 = 0 := by
  obtain ⟨e,u,path,_,_⟩ := Reloc.Args.runTo i geom ok mapped (Lower.advance miss.path)
  rw [miss.handler] at path
  exact ⟨_,path,by simp only [Model.atFrame,Regs.eval_get,miss.zero,Value.eval]⟩

end M0.Runtime.Reloc.Family.Queries.FindNext
