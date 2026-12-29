import M0.Runtime.Allocation.PackNode

/-! Exact content of the by-value argument to usable_harts. This is
the physical stack argument built by the linked code. -/

namespace M0.Runtime.Allocation.Processors.Pack
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

structure Packed (m t : Memory) (a len : PAddr) : Prop where
  header : ∀ j, j < 7 → Word t (wordAt pa j) 8 (get m (wordAt (KA.highPA (sp+8)) j))
  name : Word t (pa+0x38) 8 a
  length : Word t (pa+0x40) 8 len
  child : ∀ j, j < 5 → Word t (wordAt (pa+0x48) j) 8 (get m (wordAt (KA.highPA (sp+0xf0)) j))

variable {b : BootConfig} {m t : Memory} {r : RegMap} {i : Nat} {a len : PAddr}

theorem content (ptr : r.get 20 = a) (size : r.get 27 = len)
    (l : Written (afterA r m) t ysA) (u : Written (afterB r m) t ysB) :
    Packed m t a len := by
  simp only [Written,ysA,ysB,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at l u
  obtain ⟨h₃,h₄,h₅,h₆⟩ := l
  obtain ⟨c₄,h₀,h₁,h₂,k,n,c₀,c₁,c₂,c₃⟩ := u
  subst a len
  refine ⟨?_,k,n,?_⟩
  · intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    exact h₆
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact c₀
  · exact c₁
  · exact c₂
  · exact c₃
  exact c₄

structure Ready (b : BootConfig) (m : Memory) (a len : PAddr) (i : Nat) (s : State) : Prop where
  live : Live s.regs i
  arg : s.regs.get 10 = ptr
  link : s.regs.get 1 = ret
  held : Traversal b s.mem
  packed : Packed m s.mem a len
  writes : Writes m s.mem pa 0x70
  rest : SameRest m s.mem

theorem argsLive (q : Live r i) :
    Live (args r) i ∧ (args r).get 10 = ptr ∧ (args r).get 1 = ret :=
  ⟨⟨q.stack,q.gp,q.count,q.cpu,q.type,q.fromPtr,q.toPtr,q.threshold,q.marker,q.three⟩,rfl,rfl⟩

theorem assembled {allowHigh : Bool} (p : Plan b allowHigh) (live : Live r i) (k : r.get 20 = a)
    (n : r.get 27 = len) (tr : Traversal b m) :
    ∃ s, program.run b.ram Name.buildPC ⟨r,m⟩ 1 = some (KA.usableHarts,s) ∧ Ready b m a len i s := by
  obtain ⟨t,last,q,w,l,u,tail⟩ := step p live tr.work
  have run := first (k := 0) last rfl
  have shape := runShape run
  obtain ⟨live',arg,link⟩ := argsLive q
  refine ⟨_,run,live',arg,link,⟨tr.toHeld.keep shape ?_,tr.work.transport shape,w.keep tr.reg ?_⟩,content k n l u,w,tail⟩
  · exact fun hv hi => w.keep hv (Or.inl (Nat.le_trans (by decide +kernel) hi))
  decide +kernel

/-- Both inlined short names and names handled by memchr reach the
same packing block. The exact number of executed blocks can differ. -/
def Recognized (b : BootConfig) (m : Memory) (a len : PAddr) : Prop :=
  ∀ {allowHigh : Bool} {r : RegMap} {i : Nat}, Plan b allowHigh → Live r i → r.get 20 = a →
    ∃ k t, program.run b.ram nodePC ⟨r,m⟩ k = some (Name.buildPC,⟨t,m⟩) ∧
      Live t i ∧ t.get 20 = a ∧ t.get 27 = len

theorem short (tag : Tag b m a len) : Recognized b m a len := by
  intro _ _ _ p h addr
  exact ⟨26,_,Name.run p h addr tag⟩

theorem toUsable {allowHigh : Bool} (p : Plan b allowHigh) (h : Live r i) (addr : r.get 20 = a)
    (tag : Recognized b m a len) (tr : Traversal b m) :
    ∃ count s, program.run b.ram nodePC ⟨r,m⟩ count = some (KA.usableHarts,s) ∧ Ready b m a len i s := by
  obtain ⟨_,_,head,live,k,n⟩ := tag p h addr
  obtain ⟨t,last,ok⟩ := assembled p live k n tr
  exact ⟨_,t,transfer head last,ok⟩

end M0.Runtime.Allocation.Processors.Pack
