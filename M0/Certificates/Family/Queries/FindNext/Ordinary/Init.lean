import M0.Certificates.Family.Queries.FindNext.Ordinary.Rack

/-! Initialize the linked Rust split iterator and call next. All nine
stores, including its partially written flag words, have their actual widths. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

open SkipEnter.Validate (writeReg)

private def code := rv_sites% KA.snapshot [splitPC,splitRet]

theorem init (h : Splitting s w j len size) (area : Area d w) (sep : Separate s.cells) :
    ∃ t, Family.step mask d splitPC s = some (KA.splitNext,t) ∧
      Entry t w j size ∧ Live t w j ∧ (∃ v, t.regs.get 26 = .lit v) ∧
      Still w s.cells t.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 10 (.lit 1)
    let b := a.set 12 (.lit (addr size))
    let c := b.set 11 (.ptr (addr (j+4)))
    let u := c.set 11 (.lit 0x4000000000)
    let v := u.set 11 (.lit 0x4000000040)
    let z := v.set 10 (.lit (bp w+160))
    let ret := (z.set 1 (.lit ((rv_pc% KA.nodeFind [189])+(-4096)))).set 1 (.lit splitRet)
    let ys := plant (bp w) (fields j size) xs
    have stack : a.get 2 = .lit (bp w) := h.stack
    have bpB : b.get 2 = .lit (bp w) := h.stack
    have bpC : c.get 2 = .lit (bp w) := h.stack
    have bpV : v.get 2 = .lit (bp w) := h.stack
    have count : Slot ((Cell.mk (offset (bp w+160)) 8 (.lit 0)).put xs) (bp w+56)
        (.lit (addr size)) := apart h.info.count (.inr (by rw [area.atOff 56,area.atOff 160];omega))
    have pos : Slot ((Cell.mk (offset (bp w+168)) 8 (.lit (addr size))).put
        ((Cell.mk (offset (bp w+160)) 8 (.lit 0)).put xs)) (bp w+40) (.ptr (addr (j+4))) :=
      apart (apart h.info.text (.inr (by rw [area.atOff 40,area.atOff 160];omega)))
        (.inr (by rw [area.atOff 40,area.atOff 168];omega))
    obtain ⟨frame,keep⟩ := planted (j:=j) (size:=size) area sep
    refine ⟨⟨ret,ys⟩,?_,⟨rfl,h.stack,rfl,frame⟩,
      ⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.flag,keep⟩
    change Family.sites mask d splitPC ⟨r,xs⟩ code = _
    unfold code
    rw [writeReg 10 (.simple (.addi 10 0 1)) (.lit 1) (by intros;rfl),
      storeStep .sd 2 0 160 (.lit 0) (area.word 20) (va (k:=160) stack) rfl]
    erw [load (r:=a) 12 2 56 (.lit (addr size)) h.stack count.load]
    rw [storeStep .sd 2 12 168 (.lit (addr size)) (area.word 21) (va (k:=168) bpB) rfl]
    erw [load (r:=b) 11 2 40 (.ptr (addr (j+4))) h.stack pos.load]
    rw [storeStep .sd 2 11 176 (.ptr (addr (j+4))) (area.word 22) (va (k:=176) bpC) rfl,
      storeStep .sd 2 12 184 (.lit (addr size)) (area.word 23) (va (k:=184) bpC) rfl,
      writeReg 11 (.simple (.slli 11 10 38)) (.lit 0x4000000000) (by intros;rfl),
      writeReg 11 (.simple (.addi 11 11 64)) (.lit 0x4000000040) (by intros;rfl)]
    rw [storeStep .sd 2 0 192 (.lit 0) (area.word 24) (va (k:=192) bpV) rfl,
      storeStep .sd 2 12 200 (.lit (addr size)) (area.word 25) (va (k:=200) bpV) rfl,
      storeStep .sd 2 11 208 (.lit 0x4000000040) (area.word 26) (va (k:=208) bpV) rfl,
      storeStep .sb 2 10 216 (.lit 1) area.flag (va (k:=216) bpV) rfl,
      storeStep .sh 2 10 224 (.lit 1) area.flags (va (k:=224) bpV) rfl,
      writeReg 10 (.simple (.addi 10 2 160)) (.lit (bp w+160)) (r:=v)
        (by intros;rw [Regs.core,Regs.simple,bpV];rfl)]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
