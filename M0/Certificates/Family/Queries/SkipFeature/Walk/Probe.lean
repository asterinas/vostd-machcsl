import M0.Certificates.Family.Queries.SkipFeature.Walk.Peek
import M0.Certificates.Family.Queries.FindNext.Ordinary.Calc

/-! The first peek recognizes FDT_NOP. The second distinguishes
BEGIN_NODE from END_NODE without another cursor advance. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipReturn (body Label)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name}

open SkipEnter.Validate (branch)
open FindNext.Ordinary (alu)

def nopPC := rv_pc% KA.extensionInit [70]
def nodePC := rv_pc% KA.extensionInit [75]

inductive Probe where
  | nop | node

def Probe.entry : Probe → PAddr
  | .nop => start
  | .node => nodePC

def Probe.ret : Probe → PAddr
  | .nop => rv_pc% KA.extensionInit [66]
  | .node => rv_pc% KA.extensionInit [78]

def Probe.test : Probe → PAddr
  | .nop => rv_pc% KA.extensionInit [68]
  | .node => rv_pc% KA.extensionInit [80]

def Probe.target (k : Nat) : Probe → PAddr
  | .nop => if k = 4 then nopPC else nodePC
  | .node => if k = 1 then opened else Feature.stop

def Probe.link : Probe → PAddr
  | .nop => (rv_pc% KA.extensionInit [64])+0x1f000
  | .node => (rv_pc% KA.extensionInit [76])+0x1f000

private theorem enter (p : Probe) (h : Input f s j len) :
    ∃ t, Family.step mask d p.entry s = some (KA.peekU32,t) ∧ Input f t j len ∧
      t.regs.get 10 = .lit f.cur ∧ t.regs.get 1 = .lit p.ret := by
  cases s with
  | mk r cs =>
    let t := r |>.set 10 (.lit f.cur) |>.set 1 (.lit p.link) |>.set 1 (.lit p.ret)
    refine ⟨⟨t,cs⟩,?_,⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,h.saved,h.pos⟩,rfl,rfl⟩
    cases p with
    | nop =>
      change Family.sites mask d start ⟨r,cs⟩ (rv_sites% KA.initSnapshot [start,rv_pc% KA.extensionInit [66]]) = _
      rw [SkipEnter.move 10 8 (.lit f.cur) h.cursor];rfl
    | node =>
      change Family.sites mask d nodePC ⟨r,cs⟩ (rv_sites% KA.initSnapshot [nodePC,rv_pc% KA.extensionInit [78]]) = _
      rw [SkipEnter.move 10 8 (.lit f.cur) h.cursor];rfl

private theorem returned (p : Probe) (h : Input f s j len) (ok : s.regs.get 10 = .lit 1)
    (tag : s.regs.get 11 = .lit (addr k)) (token : k = 1 ∨ k = 2 ∨ k = 4) :
    ∃ t, Family.run mask d p.ret s 2 = some (p.target k,t) ∧ Input f t j len := by
  cases s with
  | mk r cs =>
    let a := r.set 10 (.lit 1)
    let b := a.set 11 (.lit (addr k))
    have good (pc npc : PAddr) : r.core pc npc (.andi 10 10 1) =
        Regs.write npc r 10 (some (.lit 1)) := by
      rw [Regs.core,show r.get 10 = .lit 1 from ok]; rfl
    have raw : a.integer (.addiw 11 0) = some (.lit (addr k)) := by
      rw [Regs.integer,show a.get 11 = .lit (addr k) from tag]
      rcases token with rfl|rfl|rfl <;> rfl
    have pre : Family.step mask d p.ret ⟨r,cs⟩ = some (p.test,⟨a,cs⟩) := by
      cases p with
      | nop =>
        change Family.sites mask d Probe.nop.ret ⟨r,cs⟩
          (rv_sites% KA.initSnapshot [rv_pc% KA.extensionInit [66],rv_pc% KA.extensionInit [68]]) = _
        rw [SkipReturn.assign (.andi 10 10 1) 10 (.lit 1) (good _ _)]; rfl
      | node =>
        change Family.sites mask d Probe.node.ret ⟨r,cs⟩
          (rv_sites% KA.initSnapshot [rv_pc% KA.extensionInit [78],rv_pc% KA.extensionInit [80]]) = _
        rw [SkipReturn.assign (.andi 10 10 1) 10 (.lit 1) (good _ _)]; rfl
    have last : Family.step mask d p.test ⟨a,cs⟩ = some (p.target k,⟨b,cs⟩) := by
      cases p with
      | nop =>
        change Family.sites mask d Probe.nop.test ⟨a,cs⟩
          (rv_sites% KA.initSnapshot [rv_pc% KA.extensionInit [68],nopPC]) = _
        rw [alu 11 (.addiw 11 0) (.lit (addr k)) raw,
          branch (r:=b) .BNE 11 27 16 (addr k) 4 nodePC nopPC rfl h.nop]
        rcases token with rfl|rfl|rfl <;> rfl
      | node =>
        change Family.sites mask d Probe.node.test ⟨a,cs⟩
          (rv_sites% KA.initSnapshot [rv_pc% KA.extensionInit [80],opened]) = _
        rw [alu 11 (.addiw 11 0) (.lit (addr k)) raw,
          branch (r:=b) .BNE 11 9 0x5f8 (addr k) 1 Feature.stop opened rfl h.beginTag]
        rcases token with rfl|rfl|rfl <;> rfl
    refine ⟨⟨b,cs⟩,?_,⟨⟨h.stack,h.cursor,h.beginTag,h.nop⟩,h.saved,h.pos⟩⟩
    rw [Family.run,pre,Option.bind_some,Family.run,last];rfl

theorem probe (p : Probe) (h : Input f s j len) (src : Source d dt)
    (room : 4 ≤ len) (small : len < 2^64) (word : Word dt mask j k)
    (token : k = 1 ∨ k = 2 ∨ k = 4) :
    ∃ t, Family.run mask d p.entry s 5 = some (p.target k,t) ∧ Input f t j len := by
  obtain ⟨u,call,input,ptr,ra⟩ := enter (mask:=mask) (d:=d) p h
  obtain ⟨v,read,state,ok,tag⟩ := peek input ptr ra src room small word token
  obtain ⟨t,rest,out⟩ := returned (mask:=mask) (d:=d) p state ok tag token
  have even : jumpPc p.ret = p.ret := by cases p <;> rfl
  rw [even] at read
  refine ⟨t,?_,out⟩
  rw [Family.run,call,Option.bind_some,show 4 = 2+2 by decide,run_split,read,Option.bind_some]
  exact rest

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Walk
