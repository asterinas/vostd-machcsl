import M0.Layout.FdtKeys
import M0.Certificates.LinkedKeys
import M0.Certificates.Family.Queries.Framed
import M0.Certificates.Family.Queries.Property.Name

/-! Validate the call to core::str::from_utf8 on property names at any address. The executed instructions depend on alignment.
The probes are relative to the preceding aligned address. Stack slots
and register variables belong to the caller until the first write. -/
namespace M0.Runtime.Reloc.Family.Queries.Property.Utf8
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt Pattern

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

local instance : Stack.Window := Stack.Window.deep

/-- The same UTF-8 routine is called at different depths. The
function saves twelve registers and writes a three-word result. -/
def writes (sp i : Nat) : Bool := sp-96 ≤ i && i < sp+24

variable (key : Fdt.Name)

def entry (sp r : Nat) : ISA.Snapshot :=
  ⟨Node.Name.found, (List.ofFn fun i : Fin 32 => Arg.reg (BitVec.ofFin i))
    |>.set 2 (.literal (Stack.addr sp)) |>.set 11 (.ptr ⟨.body,BitVec.ofNat 64 r⟩)
    |>.set 12 (.literal (Node.Name.count key.length)), []⟩

def observations (r : Nat) : List Pattern.Probe :=
  let bytes := fun i => BitVec.ofNat 8 (key[i]?.getD 0)
  ISA.ro LinkedKeys.asciiMask .ld 0x8080808080808080 ::
    (List.range key.length).flatMap fun i =>
      let x := BitVec.ofNat 64 (r + i)
      [ISA.body x .lb ((bytes i).setWidth 64), ISA.body x .lbu ((bytes i).setWidth 64)] ++
      if i+8 ≤ key.length ∧ (r + i) % 8 = 0 then [ISA.body x .ld (Early.read bytes i 8)] else []

def table (r : Nat) : List (List Pattern.Probe) :=
  (observations key r).foldl (fun bs q => bs.modify (ISA.index q.addr) (q :: ·)) (List.replicate 64 [])

def resume : PAddr := (rv_pc% KA.strAtOffset [33])

def saved (sp i : Nat) : Fact :=
  ⟨sp - 96 + i * 8, 8, .reg (BitVec.ofNat 5 (if i < 10 then 27 - i else 19 - i))⟩

def result (sp r : Nat) : ISA.Snapshot :=
  let ptr : Arg := .ptr ⟨.body,BitVec.ofNat 64 r⟩
  let n : Arg := .literal (BitVec.ofNat 64 key.length)
  let stack : Arg := .literal (Stack.addr sp)
  ⟨resume,
   [.reg 0, .literal resume, stack, .reg 3, .reg 4, .literal 4, .literal 240, .literal 48,
    .reg 8, .reg 9, stack, ptr, n, .literal 0, .literal (BitVec.ofNat 64 ((8-r)%8)), .literal (BitVec.ofNat 64 (key.length-15)),
    .literal (Node.Name.count key.length), .literal FdtKeys.utf8,
    .reg 18, .reg 19, .reg 20, .reg 21, .reg 22, .reg 23, .reg 24, .reg 25, .reg 26, .reg 27,
    .literal (-65), .literal (-64), .literal 244, .literal (-113)],
   ⟨sp,8,.literal 0⟩ :: ⟨sp+16,8,n⟩ :: ⟨sp+8,8,ptr⟩ :: (List.range 12).map (saved sp)⟩

def piece (sp r : Nat) : Piece := ⟨entry key sp r,result key sp r,table key r,none⟩

def Valid (sp : Nat) (key : Fdt.Name) (r : Nat) :=
  (piece key sp r).checked (writes sp) (asciiBlocks key.length r) = true

instance (sp : Nat) (key : Fdt.Name) (r : Nat) : Decidable (Valid sp key r) := by unfold Valid; infer_instance

/-- Reuse the checked cases for frequent keys. Other names can be
checked on demand using the same instruction proof. -/
theorem interrupt : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "interrupts-extended") r := by decide +kernel
theorem ndev : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "riscv,ndev") r := by decide +kernel
theorem phandle : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "phandle") r := by decide +kernel
theorem reg : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "reg") r := by decide +kernel

theorem controller : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "interrupt-controller") r := by decide +kernel
theorem compat : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "compatible") r := by decide +kernel
theorem addressCells : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "#address-cells") r := by decide +kernel
theorem interruptCells : ∀ r : Fin 8, Valid 26784 (Fdt.ascii "#interrupt-cells") r := by decide +kernel

def verify (key : Fdt.Name) (r : Fin 8) : Decidable (Valid 26784 key r) :=
  if e : key = Fdt.ascii "interrupts-extended" then isTrue (e.symm ▸ interrupt r)
  else if e : key = Fdt.ascii "riscv,ndev" then isTrue (e.symm ▸ ndev r)
  else if e : key = Fdt.ascii "phandle" then isTrue (e.symm ▸ phandle r)
  else if e : key = Fdt.ascii "reg" then isTrue (e.symm ▸ reg r)
  else if e : key = Fdt.ascii "interrupt-controller" then isTrue (e.symm ▸ controller r)
  else if e : key = Fdt.ascii "compatible" then isTrue (e.symm ▸ compat r)
  else if e : key = Fdt.ascii "#address-cells" then isTrue (e.symm ▸ addressCells r)
  else if e : key = Fdt.ascii "#interrupt-cells" then isTrue (e.symm ▸ interruptCells r)
  else inferInstance

def verifyAt (sp : Nat) (key : Fdt.Name) (r : Fin 8) : Decidable (Valid sp key r) :=
  if e : sp = 26784 then e.symm ▸ verify key r else inferInstance

theorem permits (img : Image) (dt : File) {sp : Nat} (fit : sp+24 ≤ 0x6d10) :
    Frame.Allows (Discover.data img dt) (writes sp) := by
  intro j h
  simp [writes] at h
  simp [Discover.data]; omega

def plan (sp : Nat) (img : Image) (dt : File) (pos : Nat) :
    Plan dt (Discover.data img dt) (asciiBlocks key.length (pos%8)) :=
  let r : Fin 8 := ⟨pos%8,by omega⟩
  if fit : sp+24 ≤ 0x6d10 then
    match parameters dt (pos-pos%8) 0 0 0 0 0 0 0, verifyAt sp key r with
    | some p, isTrue checked =>
      Plan.framed ⟨piece key sp r,checked⟩ p (fun c => c.model.regs)
        (discover_independent img dt) (permits img dt fit)
    | _, _ => Plan.fail
  else Plan.fail

/-- Short links run directly from the preceding result. -/
def direct (img : Image) (dt : File) (n : Nat) : Plan dt (Discover.data img dt) n where
  apply c := Family.advance (scanMask dt) (Discover.data img dt) c n
  sound h := h

/-- A complete visit from the property header to the caller, including
the UTF-8 check and the two blocks consuming its result. -/
def visitAt (sp : Nat) (img : Image) (dt : File) (k : Key) :
    Plan dt (Discover.data img dt) k.blocks :=
  ((Name.throughNul dt (Discover.data img dt) k.bytes).seq (plan k.bytes sp img dt k.pos)).seq
    (direct img dt 5)

/-- Adjacent properties share the caller and stack. Each iteration
consumes the next FDT_PROP token before reading its header. -/
def groupAt (sp : Nat) (img : Image) (dt : File) :
    (xs : List Key) → Plan dt (Discover.data img dt) (prefixBlocks xs)
  | [] => direct img dt 0
  | k::xs => ((visitAt sp img dt k).seq (direct img dt 4)).seq (groupAt sp img dt xs)

abbrev visit := visitAt 26784
abbrev group := groupAt 26784

/-- Adjacent nodes reuse the same property loop. Only the code from
the previous closing token to the next header reads a node name. -/
def siblings (img : Image) (dt : File) :
    (descend : Bool) → (xs : List Sibling) → Plan dt (Discover.data img dt) (siblingBlocks descend xs)
  | _, [] => direct img dt 0
  | descend, s::xs =>
    ((direct img dt (s.enter descend)).seq (group img dt (s.fields.map PropertyInfo.key))).seq
      (siblings img dt false xs)

def suffixPlan (img : Image) (dt : File) (p : Positions) :
    Plan dt (Discover.data img dt) p.suffixBlocks :=
  ((groupAt 26864 img dt (p.fields.map PropertyInfo.key)).seq
    (siblings img dt true p.siblings)).seq (direct img dt 18)

def suffixOf (img : Image) (dt : File) (x : Names) :
    Plan dt (Discover.data img dt) x.suffixBlocks :=
  match h : x.positions with
  | none => Plan.fail
  | some p => (suffixPlan img dt p).length (by simp [Names.suffixBlocks,h])

end M0.Runtime.Reloc.Family.Queries.Property.Utf8
