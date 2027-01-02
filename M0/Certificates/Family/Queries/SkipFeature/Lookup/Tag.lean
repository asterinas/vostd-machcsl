import M0.Certificates.Family.Queries.SkipFeature.Lookup.Stable

/-! Cpu::property tests the tag without committing the cursor advance.
The first and subsequent reads after FDT_NOP share the four linked loads. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 1400000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

open SkipEnter (byte load)
open SkipEnter.Validate (branch)
open private M0.Runtime.Reloc.Family.Queries.Nop.addStep from M0.Certificates.Family.Queries.Nop

open private M0.Runtime.Reloc.Family.Queries.SkipTail.update from M0.Certificates.Family.Queries.SkipTail.Close

def padPC := rv_pc% KA.cpuProperty [52]
def checkPC := rv_pc% KA.cpuProperty [59]

structure Ahead (f : Frame) (s : Model) (j len : Nat) : Prop extends Input f s j len where
  avail : s.regs.get 10 = .lit (addr (len+4))
  ptr : s.regs.get 11 = .ptr (addr j+4)

inductive Start (f : Frame) (s : Model) (j len : Nat) : PAddr → Prop where
  | first (h : Ready f s j len) : Start f s j len headPC
  | again (h : Ahead f s j len) : Start f s j len tagPC

structure Tagged (f : Frame) (s : Model) (j len k : Nat) : Prop extends Ahead f s j len where
  raw : s.regs.get 12 = .lit (addr k <<< 24)

def tagExit (k : Nat) := if k = 4 then padPC else checkPC

private def tagCode := rv_sites% KA.initSnapshot [tagPC,padPC]
private def loadCode := rv_sites% KA.initSnapshot [rv_pc% KA.cpuProperty [38],padPC]

private theorem header (h : Ready f s j len) (ok : f.valid mask) (room : 4 ≤ len)
    (bound : len < 2^64) :
    Family.step mask d headPC s = some (rv_pc% KA.cpuProperty [38],s) := by
  change Family.sites mask d headPC s (rv_sites% KA.initSnapshot
    [headPC,rv_pc% KA.cpuProperty [38]]) = _
  rw [branch .BLTU 10 21 120 (addr len) 4 nonePC (rv_pc% KA.cpuProperty [38])
    h.avail (h.high.s5.trans ok.2.2.2.2.1)]
  have no : bcond .BLTU (addr len) 4 = false := by
    rw [bcond,BitVec.ult,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact decide_eq_false (show ¬len < 4 by omega)
  rw [no]; rfl

private theorem loadHead (h : Ready f s j len) :
    ∃ u, Family.step mask d (rv_pc% KA.cpuProperty [38]) s =
      Family.sites mask d tagPC u tagCode ∧ Ahead f u j len := by
  cases s with
  | mk r cs =>
    let a := r.set 11 (.ptr (addr j))
    let b := a.set 10 (.lit (addr (len+4)))
    let e := b.set 11 (.ptr (addr j+4))
    refine ⟨⟨e,cs⟩,?_,⟨⟨⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,h.saved,h.pos⟩,rfl,rfl⟩⟩
    have plus : (a.get 10).add (.lit 4) = some (.lit (addr (len+4))) := by
      change (r.get 10).add _ = _
      rw [show r.get 10 = _ from h.avail,Value.add,SkipTail.add4]
    change Family.sites mask d (rv_pc% KA.cpuProperty [38]) ⟨r,cs⟩ loadCode = _
    unfold loadCode
    rw [load 11 2 0 (.ptr (addr j)) h.stack h.pos.ptr.load,
      M0.Runtime.Reloc.Family.Queries.Nop.addStep (r:=a) 10 4 (.lit (addr (len+4))) plus,
      M0.Runtime.Reloc.Family.Queries.Nop.addStep (r:=b) 11 4 (.ptr (addr j+4)) rfl]
    rfl

private theorem bytes (h : Ahead f s j len) (ok : f.valid mask) (src : Source d dt)
    (word : Word dt mask j k) (token : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) :
    ∃ t, Family.sites mask d tagPC s tagCode = some (tagExit k,t) ∧ Tagged f t j len k := by
  cases s with
  | mk r cs =>
    obtain ⟨one,two,three,zero⟩ := SkipTail.bytesFor src cs word token
    let a := r |>.set 12 (.lit 0) |>.set 13 (.lit 0) |>.set 14 (.lit (addr k)) |>.set 15 (.lit 0)
    let b := a |>.set 12 (.lit 0) |>.set 13 (.lit 0) |>.set 14 (.lit (addr k <<< 24))
    let e := b |>.set 12 (.lit 0) |>.set 13 (.lit (addr k <<< 24)) |>.set 12 (.lit (addr k <<< 24))
    refine ⟨⟨e,cs⟩,?_,⟨⟨⟨⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,h.saved,h.pos⟩,
      h.avail,h.ptr⟩,rfl⟩⟩
    have mark : e.get 22 = .lit 0x4000000 := h.high.s6.trans ok.2.2.2.2.2.1
    unfold tagCode
    rw [byte (r:=r) (p:=addr j+4) .lbu 12 11 0xffd (.lit 0) (by rw [BitVec.add_assoc]; exact one) h.ptr,
      byte (r:=r.set 12 (.lit 0)) (p:=addr j+4) .lbu 13 11 0xffe (.lit 0) (by rw [BitVec.add_assoc]; exact two) h.ptr,
      byte (r:=(r.set 12 (.lit 0)).set 13 (.lit 0)) (p:=addr j+4) .lb 14 11 0xfff (.lit (addr k)) (by rw [BitVec.add_assoc]; exact three) h.ptr,
      byte (r:=((r.set 12 (.lit 0)).set 13 (.lit 0)).set 14 (.lit (addr k))) (p:=addr j+4) .lbu 15 11 0xffc (.lit 0) (by rw [BitVec.add_assoc]; exact zero) h.ptr]
    have last : Family.sites mask d (rv_pc% KA.cpuProperty [51]) ⟨e,cs⟩
        (rv_sites% KA.initSnapshot [rv_pc% KA.cpuProperty [51],padPC]) =
        some (tagExit k,⟨e,cs⟩) := by
      rw [branch (r:=e) .BNE 12 22 22 (addr k <<< 24) 0x4000000 checkPC padPC rfl mark]
      rcases token with rfl|rfl|rfl|rfl <;> rfl
    rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0, M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 0]
    let raw := addr k <<< 24
    rcases token with rfl|rfl|rfl|rfl <;>
      rw [M0.Runtime.Reloc.Family.Queries.SkipTail.update 14 raw (go:=by dsimp only [raw]; kernel_rfl),
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 0,
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 13 raw (go:=by dsimp only [raw]; kernel_rfl),
        M0.Runtime.Reloc.Family.Queries.SkipTail.update 12 raw (go:=by dsimp only [raw]; kernel_rfl)] <;> exact last

theorem inspect (start : Start f s j len pc) (ok : f.valid mask) (src : Source d dt)
    (room : 4 ≤ len) (bound : len < 2^64) (word : Word dt mask j k)
    (token : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) :
    ∃ n t, Family.run mask d pc s n = some (tagExit k,t) ∧ Tagged f t j len k := by
  cases start with
  | first h =>
    obtain ⟨a,loadStep,ahead⟩ := loadHead (mask:=mask) (d:=d) h
    obtain ⟨t,read,out⟩ := bytes ahead ok src word token
    refine ⟨2,t,?_,out⟩
    rw [Family.run,header h ok room bound,Option.bind_some,Family.run,loadStep,read]
    rfl
  | again h =>
    obtain ⟨t,read,out⟩ := bytes h ok src word token
    have step : Family.step mask d tagPC s = some (tagExit k,t) := read
    exact ⟨1,t,by rw [Family.run,step]; rfl,out⟩

theorem dispatch (h : Tagged f s j len k) (ok : f.valid mask) (token : k = 1 ∨ k = 2 ∨ k = 3) :
    Family.step mask d checkPC s = some (if k = 3 then parsePC else nonePC,s) := by
  change Family.sites mask d checkPC s (rv_sites% KA.initSnapshot [checkPC,parsePC]) = _
  rw [branch .BNE 12 24 60 (addr k <<< 24) 0x3000000 nonePC parsePC h.raw
    (h.high.s8.trans ok.2.2.2.2.2.2.2.1)]
  rcases token with rfl|rfl|rfl <;> rfl

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
