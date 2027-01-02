import M0.Certificates.Family.Queries.SkipFeature.Lookup.Tag

/-! The NOP edge advances both words of the shared cursor. The signed
length test guards the back edge to the next tag read. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

open SkipEnter.Validate (writeReg branch)
open SkipTail (add4 cancel4 storeStep saved)
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop
open private M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf from M0.Certificates.Family.Queries.SkipReturn.Memory
open private M0.Runtime.Reloc.Family.Queries.SkipFeature.Reader.storage from M0.Certificates.Family.Queries.SkipFeature.Parse

def Frame.abi (f : Frame) (s : Model) := f.reader.abi (Cut.freeze parsePC s)

theorem Frame.storage (f : Frame) (valid : f.valid mask) (s : Model) :
    SkipEnter.Properties.Scratch (f.data img dt) f.top ∧
      SkipProperty.Area (f.data img dt) f.sp f.sp (f.abi s) :=
  M0.Runtime.Reloc.Family.Queries.SkipFeature.Reader.storage valid.1

private def padCode := rv_sites% KA.initSnapshot [padPC,rv_pc% KA.cpuProperty [58]]

private theorem setCursor (img : Image) (dt : File) (valid : f.valid mask) (s : Model) (j len : Nat) :
    Position (saved s.cells f.sp (addr j) (addr len)) f.sp j len := by
  have area := (f.storage (img:=img) (dt:=dt) valid s).2
  refine ⟨?_,M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.base.length⟩
  apply Slot.put
  · exact M0.Runtime.Reloc.Family.Queries.SkipReturn.putSelf area.base.pointer
  rw [Cell.disjoint,Bool.or_eq_true]
  exact .inr (decide_eq_true area.stream)

private theorem drop (room : 8 ≤ len) : addr (len+4) + (-8) = addr (len-4) := by
  rw [show (-8 : PAddr) = -4 + (-4) by decide,←BitVec.add_assoc,cancel4]
  exact (congrArg (· + (-4 : PAddr)) (congrArg addr (show len = len-4+4 by omega))).trans
    (cancel4 (len-4))

theorem pad (h : Tagged f s j len 4) (valid : f.valid mask) (room : 8 ≤ len)
    (signed : len < 2^63) :
    ∃ t, Family.step mask (f.data img dt) padPC s = some (tagPC,t) ∧
      Ahead f t (j+4) (len-4) := by
  have area := (f.storage (img:=img) (dt:=dt) valid s).2
  cases s with
  | mk r cs =>
    let e := r.set 12 (.lit (addr (len-4)))
    let b := e.set 10 (.lit (addr len))
    let g := b.set 11 (.ptr (addr (j+4)+4))
    let t := Model.mk g (saved cs f.sp (addr (j+4)) (addr (len-4)))
    have taken : bcond .BLT 7 (addr len) = true := by
      have := SkipTail.enough room signed
      simpa [bcond] using this
    have dec (pc npc : PAddr) : r.core pc npc (.simple (.addi 12 10 0xff8)) =
        Regs.write npc r 12 (some (.lit (addr (len-4)))) := by
      have a : r.get 10 = .lit (addr (len+4)) := h.avail
      rw [Regs.core,Regs.simple,a,Value.add]
      change Regs.write npc r 12 (some (.lit (addr (len+4) + (-8)))) = _
      rw [drop room]
    have sub : (e.get 10).add (.lit (-4)) = some (.lit (addr len)) := by
      rw [show e.get 10 = _ from h.avail,Value.add,cancel4]
    have nextPtr : b.get 11 = .ptr (addr (j+4)) := by rw [←add4]; exact h.ptr
    have step : Family.step mask (f.data img dt) padPC ⟨r,cs⟩ = some (tagPC,t) := by
      change Family.sites mask (f.data img dt) padPC ⟨r,cs⟩ padCode = _
      unfold padCode
      rw [writeReg 12 (.simple (.addi 12 10 0xff8)) (.lit (addr (len-4))) dec,
        M0.Runtime.Reloc.Family.Queries.Nop.addStep (r:=e) 10 0xffc (.lit (addr len)) sub,
        storeStep (r:=b) .sd 2 11 0 (.ptr (addr (j+4))) area.base.pointer
          (by rw [show b.get 2 = .lit f.sp from h.stack]; rfl) nextPtr,
        storeStep (r:=b) .sd 2 12 8 (.lit (addr (len-4))) area.base.length
          (by rw [show b.get 2 = .lit f.sp from h.stack]; rfl) rfl,
        M0.Runtime.Reloc.Family.Queries.Nop.addStep (r:=b) 11 4 (.ptr (addr (j+4)+4))
          (by rw [nextPtr]; rfl),
        branch (r:=g) .BLT 23 10 0x1fd4 7 (addr len) tagPC (rv_pc% KA.cpuProperty [58])
          (h.high.s7.trans valid.2.2.2.2.2.2.1) rfl,taken]
      rfl
    have path : Family.run mask (f.data img dt) padPC ⟨r,cs⟩ 1 = some (tagPC,t) := by
      rw [Family.run,step]; rfl
    refine ⟨t,step,⟨⟨⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      h.saved.run valid path,setCursor img dt valid ⟨r,cs⟩ _ _⟩,?_,rfl⟩⟩
    rw [show len-4+4 = len by omega]
    rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
