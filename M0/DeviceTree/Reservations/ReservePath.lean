import M0.DeviceTree.Reservations.ReserveStart
import M0.DeviceTree.Memory.RamBoot

/-! Certificates for the empty reservation map, the missing reserved-memory
node and the final initramfs query. All DTB pointers are relative. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Reserve
open Geometry M0.Regions

local instance : Stack.Window := Stack.Window.deep

def seed (regs : List (Reg × Addr)) (cells : Cells) : Model :=
  ⟨regs.foldl (fun r p => r.set p.1 (.lit p.2)) Regs.init,cells⟩

def start (dt : File) := Cut.freeze pc (seed initial
  [⟨0x9de8,8,.ptr (off dt)⟩,⟨0x9df0,8,.lit (left dt)⟩])

def initStart := Cut.freeze KA.initramfs (seed CollectStart.final [])

def initData (img : Image) (dt : File) : Data :=
  { Discover.data img dt with extra := Args.extra dt }

def answer (dest : Addr) (regs : List (Reg × Addr)) (j : Nat) (t : Cut) : Bool :=
  t.pc == dest && (regs.all fun (d,x) => d != 0 && decide (t.model.regs.get d = .lit x)) &&
  decide (t.model.regs.get 3 = .reg 3) && decide (lookup j 8 t.cells = some (.lit 0))

def empty := answer CollectStart.pc CollectStart.initial 0x9d58
def noInitrd := answer CollectEnd.pc CollectEnd.initial 0x9e08

def Verified (img : Image) (dt : File) (n k : Nat) : Prop :=
  (off dt).toNat < dt.size ∧
  (∃ t, Cut.advance (Discover.data img dt) (start dt) n = some t ∧ empty t = true) ∧
  (∃ t, Cut.advance (initData img dt) initStart k = some t ∧ noInitrd t = true)

theorem seed_eq (regs : List (Reg × Addr)) (cs : Cells) (e : Env) (st : Bytes) (m : Memory)
    (h : Reserved.known e.regs regs = true) :
    (seed regs cs).state e st m = Stack.frame e.regs st m := by
  have update (r : Regs) (xs : List (Reg × Addr)) :
      (xs.foldl (fun z p => z.set p.1 (.lit p.2)) r).eval e = Reserved.update (r.eval e) xs := by
    induction xs generalizing r with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨j,v⟩ := x
      rw [List.foldl_cons,ih,Regs.eval_set,Reserved.update]
      rfl
  unfold seed Model.state
  simp only [update]
  change Stack.frame (Reserved.update e.regs regs) st m = _
  rw [Reserved.update_eq _ _ h]

theorem post {e : Env} {u : Bytes} {c : Cut} {dest : Addr} {regs : List (Reg × Addr)} {j : Nat}
    (ok : answer dest regs j c = true) (mem : Match e u c.model.cells) (gp : bootGP e.regs) :
    c.pc = dest ∧ Reserved.known (c.model.regs.eval e) regs = true ∧
      bootGP (c.model.regs.eval e) ∧ read u j 8 = 0 := by
  simp only [answer,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨pc,hr⟩,live⟩,out⟩ := ok
  refine ⟨pc,?_,?_,?_⟩
  · apply List.all_eq_true.mpr
    rintro ⟨d,x⟩ hd
    have eq := List.all_eq_true.mp hr (d,x) hd
    simp only [Bool.and_eq_true,decide_eq_true_eq,checkWord_eq] at eq ⊢
    rw [Regs.eval_get,eq.2]
    exact ⟨eq.1,rfl⟩
  · rw [bootGP,Regs.eval_get,live]
    exact gp
  rw [mem.lookup out,trunc8]
  rfl

end Reserve

end M0.Runtime.Reloc
