import M0.Certificates.Family.Queries.FindNext.Inspect
import M0.Certificates.Family.Queries.FindTail.Proof

/-! Missing direct components in the reservation pass.
The direct lookup and its alias retry use different result slots, one
of which is above the contiguous recursive scratch space. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipReturn (Slot)
open Pattern (Arg Params Fact)
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

local instance activeReserveClose : Stack.Window := .whole

variable {img : Image} {dt : File} {mask : Mask} {j k limit depth stop m n : Nat}
  {s u : Model} {t q : Cut} {a : SiteInfo} {p : Params} {xs ys : Cells}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.save
  M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf
  from M0.Certificates.Family.Queries.SkipReturn.Memory

def reservedKey := rv_addr% KA.snapshot
  [(rv_pc% KA.parse_memory_regions [184]),(rv_pc% KA.parse_memory_regions [185])]
def aliasKey := rv_addr% KA.snapshot [(rv_pc% KA.findNode [40]),(rv_pc% KA.findNode [43])]
def direct : SiteInfo := ⟨0x69a0,0x6c40,Stack.addr 0x9d58,⟨reservedKey+1,15⟩⟩
def aliases : SiteInfo := ⟨0x69a0,0x6cb8,Stack.addr 0x6c80,⟨aliasKey+1,7⟩⟩

/-- The linked caller has recovered the two registers and the stack
pointer needed for resumption. It has written a null node. -/
structure Back (a : SiteInfo) (u : Model) : Prop where
  pcStack : u.regs.get 2 = .lit ((a.stack+80)+336)
  dst : u.regs.get 8 = .lit a.out
  cur : u.regs.get 9 = .lit a.cursor
  zero : Slot u.cells (a.out+0) (.lit 0)

private theorem keep {padded : Bool}
    (done : FindTail.Result s u a.cursor a.out stop limit .endNode padded) :
    Keeps s.cells u.cells a.stack a.cursor a.out := by
  intro p v safe h
  rw [done.cells]
  cases padded
  · exact (h.save safe.2.2.1).put _ safe.2.2.2
  exact ((h.save safe.2.2.1).save safe.2.2.1).put _ safe.2.2.2

structure Frame (a : SiteInfo) (img : Image) (dt : File) : Prop where
  scope : Scope a 0x6d10 true
  save : FindTail.Frame (Discover.data img dt) a.cursor a.out

theorem close (route : Chain a img dt mask limit j k stop depth)
    (fit : Fits a img dt limit) (frm : Frame a img dt)
    (tail : SkipTail.Tail dt mask (stop+4) (limit-8) .endNode)
    (room : 8 ≤ limit) (pc : t.pc = FindTail.descend)
    (args : Ready t.model a.stack a.cursor a.out a.key j limit) (sep : Separate t.cells) :
    ∃ n q, Family.advance mask (Discover.data img dt) t n = some q ∧
      q.pc = FindTail.restore ∧ Back a q.model ∧
      Keeps t.model.cells q.model.cells a.stack a.cursor a.out := by
  let first := Cut.freeze t.pc t.model
  have live : Ready first.model a.stack a.cursor a.out a.key j limit := by
    simp only [first,Cut.thaw]
    exact args
  have init : Family.advance mask (limited img dt 0x6d10 true) t 0 = some first := rfl
  obtain ⟨_,_,atCall,node,kept,_⟩ := route.enterFrom fit frm.scope sep init pc live
  have le := tail.ends.1
  obtain ⟨_,r,test,more,_⟩ := atCall.inspect fit node (by omega)
  obtain ⟨n,u,padded,endAt,done⟩ := FindTail.exhausted (dt:=dt)
    ⟨rfl,rfl,fit.small⟩ frm.save test.input tail (by omega) fit.signed
  let q := Cut.freeze FindTail.restore u
  have endRun : Family.advance mask (Discover.data img dt) r n = some q := by
    rw [Family.advance,test.pc,endAt,Option.map_some]
  refine ⟨_,q,maskCombine test.guarded endRun,rfl,?_⟩
  simp only [q,Cut.thaw]
  simp only [first,Cut.thaw] at kept
  refine ⟨⟨done.stack.trans test.live.stack,done.result,done.ptr,?_⟩,
    kept.trans (more.trans (keep done))⟩
  rw [done.cells]
  exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf frm.save.result

end M0.Runtime.Reloc.Family.Queries.FindNext.Reservations
