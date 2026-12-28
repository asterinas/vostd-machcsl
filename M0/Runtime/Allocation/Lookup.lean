import M0.Runtime.Allocation.LookupSearch
import M0.Runtime.Allocation.Mmu

/-! Apply the machine-level containing-node search at any of the
three stack positions used by count_processors and is_usable_hart. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

open M0.Runtime.Node.Cpus

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {b : BootConfig} {u : RegMap} {s : Bytes} {key : Fdt.Name} {target : Nat}

theorem Search.name (h : Search b m pa dt q n target key j) : keyVA pa dt (keyOff dt target) ≠ 0 := by
  induction h with
  | hit f _ _ _ => exact f.nonzero
  | miss _ _ _ ih => exact ih

def Request (b : BootConfig) (m : Memory) (pa : PAddr) (dt : File) (j : Nat)
    (q n a : PAddr) (k : Nat) :=
  ∃ target key, Search b m pa dt q n target key j ∧
    Node.Property.address pa dt (target+12) = a ∧ Node.Property.count dt target = k

theorem Source.keep (h : Source st pa dt j)
    (f : ∀ k, desc ≤ k → k < desc+112 → s k = st k) : Source s pa dt j := by
  have eq (i : Nat) (hi : i + 8 ≤ 112) : read s (desc + i) 8 = read st (desc + i) 8 :=
    Allocation.read_ext _ _ _ _ fun j hj => f _ (by omega) (by omega)
  exact ⟨(eq 72 (by decide)).trans h.tree,(eq 80 (by decide)).trans h.slice.ptr,
    (eq 88 (by decide)).trans h.slice.len⟩

theorem Source.outside (h : Source st pa dt j) (l : Layout off out)
    (post : Outside st s off out) : Source s pa dt j := by
  have := l.before
  have := l.separate
  have bound : 0x3d20 ≤ desc := by decide +kernel
  exact h.keep (fun k lo hi => post k (by omega) (by omega))

theorem lookup {a : PAddr} {k : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (reader : Reader b.ram m pa dt)
    (l : Layout off out) (h : Query r (addr (off+192)) (addr out) q n ret)
    (source : Source st pa dt j) (req : Request b m pa dt j q n a k)
    (even : ret.toNat % 2 = 0 := by decide +kernel) :
    ∃ blocks v t, program.run b.ram KA.cpuProperty (frame r st m) blocks =
        some (ret,frame v t m) ∧ Returned r v ∧ Found t out a k ∧
      Source t pa dt j ∧ Outside st t off out := by
  obtain ⟨target,key,search,rfl,rfl⟩ := req
  have args : Search b m pa dt (r.get 12) (r.get 13) target key j := by
    rw [h.key,h.len]
    exact search
  obtain ⟨z,v,t,exec,regs,fields,post⟩ := run p reader l source h.sp h.ptr h.dst
    (by rw [h.ra]; exact even) args
  rw [h.ra] at exec
  exact ⟨z,v,t,exec,regs,⟨by rw [fields.name]; exact search.name,fields.raw,fields.len⟩,
    source.outside l post,post⟩

theorem Returned.savedAll (h : Node.Property.Returned r u) (d : Reg)
    (ok : d = 8 ∨ d = 9 ∨ 18 ≤ d.toNat ∧ d.toNat ≤ 27) : u.get d = r.get d := by
  rcases ok with rfl | rfl | lo
  · exact h.s0
  · exact h.s1
  by_cases e : d = 18
  · subst d
    exact h.s2
  have ne : d.toNat ≠ 18 := fun eq => e (BitVec.eq_of_toNat_eq eq)
  exact h.saved d (by omega) lo.2

theorem live {i : Nat} (h : Live r i) (post : Node.Property.Returned r u) : Live u i :=
  ⟨post.sp.trans h.stack,post.gp.trans h.gp,(congrArg (BitVec.extractLsb' 0 32) post.s0).trans h.count,
    post.s1.trans h.cpu,post.s2.trans h.type,(post.saved 21 (by decide) (by decide)).trans h.fromPtr,
    (post.saved 22 (by decide) (by decide)).trans h.toPtr,(post.saved 23 (by decide) (by decide)).trans h.threshold,
    (post.saved 24 (by decide) (by decide)).trans h.marker,(post.saved 25 (by decide) (by decide)).trans h.three⟩

end M0.Runtime.Allocation.Processors.Lookup
