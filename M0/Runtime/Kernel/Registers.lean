import M0.Runtime.TailBoot
import M0.Runtime.ResetGprs

/-! Register inputs needed to reuse the existing deterministic replay.
The parser overwrites t5 and t6 before reading them. Recheck this fact
on its decoded move lists whenever the linked prologue changes. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Rust.Fdt

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private def agreesOutside (pending : List (BitVec 5)) (r q : RegMap) :=
  ∀ j, j ∉ pending → r j = q j

private theorem agreesOutside.get {xs r q} (h : agreesOutside xs r q) {j}
    (ok : j ∉ xs) : r.get j = q.get j := by
  simp only [RegMap.get,h j ok]

private theorem agreesOutside.set {xs r q} (h : agreesOutside xs r q) (j v) :
    agreesOutside xs (r.set j v) (q.set j v) := by
  intro a ok
  simp only [RegMap.set,h a ok]

private theorem agreesOutside.write {xs r q} (h : agreesOutside xs r q) (j v) :
    agreesOutside (xs.filter (· != j)) (r.set j v) (q.set j v) := by
  intro i hi
  simp only [List.mem_filter,bne_iff_ne] at hi
  by_cases eq : i = j
  · simp only [RegMap.set,eq,ite_true]
  exact h.set j v i (fun mem => hi ⟨mem,eq⟩)

private def uses : Rust.Fdt.Expr → List (BitVec 5)
  | .byte .. | .lui .. => []
  | .or s t => [s,t]
  | .andi s _ | .slli s _ | .slliw s _ | .srli s _ | .addi s _ => [s]

private def permitted (xs : List (BitVec 5)) (m : Move) :=
  (uses m.x).all fun j => decide (j ∉ xs)

private def scan (xs : List (BitVec 5)) : List Move → Option (List (BitVec 5))
  | [] => some xs
  | m :: ms => if permitted xs m then scan (xs.filter (· != m.d)) ms else none

private theorem scan_sound {xs ys r q} (h : agreesOutside xs r q) (header : Header)
    {ms : List Move} (ok : scan xs ms = some ys) :
    agreesOutside ys (run header r ms) (run header q ms) := by
  induction ms generalizing xs r q with
  | nil => simp only [scan,Option.some.injEq] at ok; subst ys; exact h
  | cons m ms ih =>
    rw [scan] at ok
    split at ok
    · rename_i safe
      have value : m.x.value header r = m.x.value header q := by
        simp only [permitted,List.all_eq_true,decide_eq_true_eq] at safe
        have reads : ∀ j ∈ uses m.x, r.get j = q.get j := fun j hj => h.get (safe j hj)
        generalize m.x = x at reads ⊢
        cases x <;> simp [uses] at reads <;> simp only [Rust.Fdt.Expr.value,reads]
      rw [run,run]
      apply ih _ ok
      unfold Move.next
      rw [value]
      exact h.write _ _
    · contradiction

private def temporaries : List (BitVec 5) := [30,31]

private theorem parsed_eq {r q} (same : agreesOutside temporaries r q) (hdr : Header) :
    returnRegs r hdr = returnRegs q hdr := by
  have one := scan_sound same hdr (show scan temporaries sizeMoves = some temporaries by decide +kernel)
  have two := scan_sound (one.set 13 40) hdr
    (show scan temporaries magicMoves = some temporaries by decide +kernel)
  have three := scan_sound (two.set 2 spillVA) hdr
    (show scan temporaries bodyMoves = some [] by decide +kernel)
  have body : bodyRegs r hdr = bodyRegs q hdr := funext fun j => three j (by simp)
  unfold returnRegs
  rw [body,same.get (j := 8) (by decide),same.get (j := 9) (by decide)]

/-- ra, tp and the twelve saved integer registers in the current boot image. -/
def entryRegisters (f : RegFile) : Prop :=
  [f .x1,f .x4,f .x8,f .x9,f .x18,f .x19,f .x20,f .x21,f .x22,
    f .x23,f .x24,f .x25,f .x26,f .x27] = List.replicate 14 0

private def overwritten : List (BitVec 5) := [1,2,3,5,6,7,12,13,14,15,16,17,28,29,30,31]

private theorem incoming [platform : Board] {f g : RegFile} {hid blob : PAddr}
    (a : HandoffAt f hid blob) (b : HandoffAt g hid blob)
    (hf : entryRegisters f) (hg : entryRegisters g) :
    agreesOutside overwritten (handoffRegs f) (handoffRegs g) := by
  have same := hf.trans hg.symm
  have x10 := a.2.2.2.2.1.trans b.2.2.2.2.1.symm
  have x11 := a.2.2.2.2.2.1.trans b.2.2.2.2.2.1.symm
  simp only [List.cons.injEq,and_true] at same
  obtain ⟨_,tp,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11⟩ := same
  have keys : ∀ j : BitVec 5, j ∉ overwritten → j ∈
      [0,4,8,9,10,11,18,19,20,21,22,23,24,25,26,27] := by decide +kernel
  intro j hj
  have key := keys j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact tp
  · exact s0
  · exact s1
  · exact x10
  · exact x11
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11

private theorem console_eq {r q : RegMap} (h : agreesOutside overwritten r q) (blob : PAddr) :
    agreesOutside temporaries (Rust.fdtRegsAt blob (Rust.callRegs (Bss.rustRegs r)))
      (Rust.fdtRegsAt blob (Rust.callRegs (Bss.rustRegs q))) := by
  have fence : agreesOutside [1,2,3,12,13,14,15,16,17,30,31] (Bare.fenceRegs r) (Bare.fenceRegs q) :=
    ((((h.write 5 _).write 6 _).write 7 _).write 28 _).write 29 _
  have final : agreesOutside [1,3,12,13,14,15,16,17,30,31] (M0.finalRegs r) (M0.finalRegs q) :=
    (((fence.set 6 _).write 2 _).set 5 _).set 5 _
  have rust : agreesOutside [1,12,13,14,15,16,17,30,31] (Bss.rustRegs r) (Bss.rustRegs q) :=
    (((final.set 6 _).set 5 _).write 3 _).set 5 _
  have prologue : agreesOutside [1,15,16,17,30,31] (Rust.prologueRegs (Bss.rustRegs r))
      (Rust.prologueRegs (Bss.rustRegs q)) := by
    unfold Rust.prologueRegs
    rw [rust.get (j := 10) (by decide),rust.get (j := 11) (by decide)]
    exact ((((rust.set 2 _).write 12 _).write 13 _).set 10 _).write 14 _
  have serial := ((prologue.set 10 2).set 11 2).write 15 0
  have amo : agreesOutside [1,17,30,31] (Rust.beforeAmo (Bss.rustRegs r))
      (Rust.beforeAmo (Bss.rustRegs q)) :=
    ((serial.set 10 _).set 11 _).write 16 _
  have debug := ((amo.write 17 0x4442434e).set 16 2).set 10 0x45
  exact ((debug.set 11 _).set 10 _).write 1 _

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)

theorem referenceRegisters : entryRegisters (i.handoffFile k) := by
  have h : hartGprs (i.handoffFile k) =
      hartGprs (Reset.landAt (bootHid (i.hart k)) pa bootSeed) := bootGprs _ _ _
  simp only [hartGprs,List.cons.injEq,and_true] at h
  unfold entryRegisters
  simp only [h]
  rfl

theorem entryRegisters.start {f : RegFile} (abi : i.Handoff k f) (h : entryRegisters f) (img : Image) :
    i.tailStart k img f = i.tailStart k img (i.handoffFile k) := by
  have canon := i.referenceRegisters k
  have ra : f .x1 = i.handoffFile k .x1 := (List.cons.inj (h.trans canon.symm)).1
  have ref : i.Handoff k (i.handoffFile k) := (Reset.witnessAt (i.hart k)).handoffAt _ _
  have regs := parsed_eq (console_eq (incoming (f := f) (g := i.handoffFile k)
    (hid := bootHid (i.hart k)) (blob := pa) abi ref h canon) pa) (Dtb.byte dt)
  let assemble := fun (saved : PAddr) (out : RegMap) =>
    let r := Chosen.regs pa (Rust.PostFdt.exitRegs pa out (record pa dt))
    Early.State.mk (Find.regs pa dt r) (i.tailSpans k img saved r out)
  have eq := congr (congrArg assemble ra) regs
  exact eq

end M0.Runtime.Input
