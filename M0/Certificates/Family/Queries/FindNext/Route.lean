import M0.Certificates.Family.Queries.FindNext.Ordinary.Prefix

/-! Select and decode rejected siblings from a reusable comparison library. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipEnter.Function (Tree Agrees)
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window]

variable {img : Image} {dt : File} {mask : Mask} {j k mid limit depth stop m fuel : Nat}
  {s : Model} {t : Cut}

structure SiteInfo where
  top : Nat
  point : Nat
  out : PAddr
  key : Key

def SiteInfo.stack (a : SiteInfo) := SkipReturn.lower (Stack.addr a.top)
def SiteInfo.cursor (a : SiteInfo) := Stack.addr a.point

structure Fits (a : SiteInfo) (img : Image) (dt : File) (limit : Nat) : Prop where
  size : limit ≤ dt.size
  small : dt.size < 2^64
  signed : limit < 2^63
  aligned : a.top%8 = 0
  ptr : a.point%8 = 0
  below : a.top+80 ≤ a.point
  fits : a.point+16 ≤ 0xce70
  ro : SkipReturn.MaskLiteral (searchData img dt)

/-- A successful name mismatch and a decoder result for one entire
subtree. The depth is local to this invocation. -/
structure Node (a : SiteInfo) (img : Image) (dt : File) (mask : Mask)
    (limit j stop depth : Nat) : Prop where
  mismatch : ∀ reserve, Rejected mask (comparison img dt reserve) a.stack a.cursor a.out a.key j limit
  decoded : Tree.decode dt mask limit j true = some (stop,depth)
  room : 80*(depth+1)+192 ≤ a.top

/-- A nonempty chain of siblings rejected by the current search. It
ends at an arbitrary selected node. All intervening cursors are derived
from the preceding closing token. -/
inductive Chain (a : SiteInfo) (img : Image) (dt : File) (mask : Mask)
    (limit : Nat) : Nat → Nat → Nat → Nat → Prop where
  | last {j stop depth : Nat} (node : Node a img dt mask limit j stop depth) :
      Chain a img dt mask limit j j stop depth
  | more {j k mid stop depth h : Nat} (node : Node a img dt mask limit j mid h)
      (rest : Chain a img dt mask limit (mid+4) k stop depth) :
      Chain a img dt mask limit j k stop depth

variable {a : SiteInfo}

theorem Node.tree (h : Node a img dt mask limit j stop depth) (ok : Fits a img dt limit) :
    ∃ key, Tree dt mask limit j stop depth key true :=
  Tree.ofBytes ok.size h.decoded

theorem Node.opening (h : Node a img dt mask limit j stop depth) (ok : Fits a img dt limit) :
    SkipTail.Word dt mask j 1 ∧ j+4 ≤ limit := by
  obtain ⟨_,node⟩ := h.tree ok
  obtain ⟨_,props,children⟩ := node.contents
  have := props.bound
  have := children.bounds
  unfold SkipReturn.body at *
  exact ⟨node.tag,by omega⟩

theorem Chain.first (route : Chain a img dt mask limit j k stop depth) :
    ∃ u v, Node a img dt mask limit j u v := by
  cases route with
  | last h | more h _ => exact ⟨_,_,h⟩

theorem Chain.walk (route : Chain a img dt mask limit j k stop depth) (ok : Fits a img dt limit) :
    Agrees dt limit j stop := by
  induction route with
  | last h =>
    obtain ⟨_,node⟩ := h.tree ok
    exact node.walk
  | more h rest ih =>
    obtain ⟨_,node⟩ := h.tree ok
    intro hdr stack state n result endAt aligned hit
    obtain ⟨al,st,m,lt,more⟩ := node.walk hdr stack state n result endAt aligned hit
    obtain ⟨eq,u,k,less,done⟩ := ih hdr stack st m result endAt al more
    exact ⟨eq,u,k,by omega,done⟩

/-- One checked path in the library must have the calling convention of
the current search. A miss in the cache is never a proof of a name miss. -/
def Template.matchesAt (x : Template) (a : SiteInfo) (img : Image) (dt : File)
    (mask : Mask) (j limit : Nat) :=
  decide (x.frame.stack = a.stack ∧ x.frame.cursor = a.cursor ∧ x.frame.out = a.out ∧
          x.frame.key.path = a.key.path ∧ x.frame.key.width = a.key.width) &&
    Ordinary.accepts x mask img dt j limit

structure Library where
  paths : List Template
  verified : ∀ x ∈ paths, Ordinary.Prologue x

def Library.read (lib : Library) (a : SiteInfo) (img : Image) (dt : File) (mask : Mask)
    (limit : Nat) (select : Nat → Bool) : Nat → Nat → Option (Nat × Nat × Nat)
  | 0,_ => none
  | n+1,j => do
    guard (lib.paths.any fun x => x.matchesAt a img dt mask j limit)
    let (stop,depth) ← Tree.decode dt mask limit j true
    guard (80*(depth+1)+192 ≤ a.top)
    if select j then some (j,stop,depth)
    else lib.read a img dt mask limit select n (stop+4)

def Library.scan (lib : Library) (a : SiteInfo) (img : Image) (dt : File) (mask : Mask)
    (limit j : Nat) (select : Nat → Bool) :=
  lib.read a img dt mask limit select ((limit-j)/4) j

private theorem Library.mismatch {lib : Library}
    (hit : (lib.paths.any fun x => x.matchesAt a img dt mask j limit) = true) :
    ∀ reserve, Rejected mask (comparison img dt reserve) a.stack a.cursor a.out a.key j limit := by
  obtain ⟨x,mem,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨eq,applyOk⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨stack,cur,out,path,width⟩ := of_decide_eq_true eq
  have key : x.frame.key = a.key := by
    have pair (v z : Key) (p : v.path = z.path) (w : v.width = z.width) : v = z := by
      cases v; cases z; cases p; cases w; rfl
    exact pair _ _ path width
  rw [←stack,←cur,←out,←key]
  exact (lib.verified x mem).reject applyOk

private theorem Library.read_ok {lib : Library} {select : Nat → Bool}
    (hit : lib.read a img dt mask limit select fuel j = some (k,stop,depth)) :
    Chain a img dt mask limit j k stop depth ∧ select k = true := by
  induction fuel generalizing j with
  | zero => contradiction
  | succ n ih =>
    rw [read] at hit
    obtain ⟨_,found,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨mid,d⟩,tree,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,room,hit⟩ := Option.bind_eq_some_iff.mp hit
    have node : Node a img dt mask limit j mid d :=
      ⟨lib.mismatch (by apply Classical.byContradiction; intro neg; simp [guard,neg] at found),tree,
        by apply Classical.byContradiction; intro neg; simp [guard,neg] at room⟩
    split at hit
    · rename_i selected
      cases hit
      exact ⟨.last node,selected⟩
    obtain ⟨rest,selected⟩ := ih hit
    exact ⟨.more node rest,selected⟩

theorem Library.sound {lib : Library} {select : Nat → Bool}
    (hit : lib.scan a img dt mask limit j select = some (k,stop,depth)) :
    Chain a img dt mask limit j k stop depth ∧ select k = true :=
  Library.read_ok hit

end M0.Runtime.Reloc.Family.Queries.FindNext
