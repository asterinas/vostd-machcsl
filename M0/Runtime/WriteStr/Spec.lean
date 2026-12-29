import M0.Boot.Firmware.SbiCall
import M0.Runtime.Allocation.Instructions
import M0.Code.Block

/-! ABI of SbiSerial::write_str. The pointer in a1 is never read for
an empty slice. A nonempty slice changes MEPC through the debug-console
ECALL. Preserve the entire memory and the caller's return address. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped M0.Bare

def readable (bank : RamBank) (m : Memory) (limit : PAddr) : PAddr → List (BitVec 8) → Prop
  | pos, [] => pos = limit
  | pos, x::xs => pos ≠ limit ∧ legal pos 1 bank = true ∧
      Report.Word m (physical pos) 1 x ∧ readable bank m limit (pos+1) xs

structure Live (dest : PAddr) (r : RegMap) (pos limit : PAddr) (byte : BitVec 8) : Prop where
  link : withWord (r.get 1) (fun x => jumpPc (x + 0#64)) = dest
  selector : r.get 16 = 2
  extension : r.get 17 = 0x4442434e
  cursor : r.get 13 = pos
  bound : r.get 12 = limit
  data : r.get 10 = BitVec.setWidth 64 byte

def updated (r : RegMap) (p err value : PAddr) :=
  ((Sbi.resultRegs r err value).set 10 (p+1)).set 13 (p+1)

def sent (r : RegMap) (limit value : PAddr) := ((r.set 11 value).set 13 limit).set 10 0

end M0.Runtime.Format.Console

namespace M0.Runtime.WriteStr
open MachCSL M0.Early M0.Mapped M0.Bare Iris Iris.BI M0.Sbi Format.Console

structure Layout where
  entry : PAddr
  request : PAddr
  start : List Site
  empty : List Site
  more : List Site
  last : List Site

def Layout.service (l : Layout) : Switch.Code := [(l.request,Sbi.call)]
def Layout.loop (l : Layout) := l.service ++ (Early.code l.more ++ Early.code l.last)
def Layout.rows (l : Layout) : List (BitVec 8) → Switch.Code
  | [] => Early.code l.empty
  | _::_ => Early.code l.start ++ l.loop

def target (r : RegMap) := jumpPc (r.get 1)
def limit (r : RegMap) := r.get 12 + r.get 11

def request (r : RegMap) (x : BitVec 8) :=
  let q := (((r.set 13 (r.get 11)).set 10 0x44424000).set 12 (limit r)).set 17 0x4442434e
  (q.set 16 2).set 10 (BitVec.setWidth 64 x)

def result (r : RegMap) (v : PAddr) : List (BitVec 8) → RegMap
  | [] => r.set 10 0
  | x::_ => sent (request r x) (limit r) v

def after (l : Layout) (c : MConf) : List (BitVec 8) → MConf
  | [] => c
  | _::_ => post c l.request

structure Args (bank : RamBank) (m : Memory) (r : RegMap) (xs : List (BitVec 8)) : Prop where
  size : (r.get 12).toNat = xs.length
  text : readable bank m (limit r) (r.get 11) xs

/-- Proof obligations of the four decoded blocks. Link discharges all
fields for the concrete writer. No execution facts are asked of its callers. -/
structure Blocks (l : Layout) : Prop where
  fetch : ∀ [Board] [BootWindow], fetchOK l.request
  start : ∀ {bank m r x}, r.get 12 ≠ 0 → legal (r.get 11) 1 bank = true →
    Report.Word m (physical (r.get 11)) 1 x →
    Early.run l.entry ⟨r,m⟩ l.start bank = some (l.request,⟨request r x,m⟩)
  empty : ∀ {r : RegMap} (m bank), r.get 12 = 0 →
    Early.run l.entry ⟨r,m⟩ l.empty bank = some (target r,⟨r.set 10 0,m⟩)
  more : ∀ {r dest pos stop byte bank m x} (err val : PAddr),
    Live dest r pos stop byte → pos+1 ≠ stop → legal (pos+1) 1 bank = true →
    Report.Word m (physical (pos+1)) 1 x →
    let t := (updated r pos err val).set 10 (BitVec.setWidth 64 x)
    Early.run (l.request+4) ⟨resultRegs r err val,m⟩ l.more bank =
      some (l.request,⟨t,m⟩) ∧ Live dest t (pos+1) stop x
  last : ∀ {r dest pos stop byte} (err val : PAddr) (m bank),
    Live dest r pos stop byte → pos+1 = stop →
    Early.run (l.request+4) ⟨resultRegs r err val,m⟩ l.last bank =
      some (dest,⟨sent r stop val,m⟩)

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- A firmware call may change the configuration. With zero bytes the
original configuration reaches the return continuation unchanged. -/
def Contract (l : Layout) (cpu : CPU) (c : MConf) (vec : PAddr) (F : IProp GF)
    (img : Image) (r : RegMap) (m : Memory) (xs : List (BitVec 8))
    (K : IProp GF := T cpu) : Prop :=
  windows img (l.rows xs) ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu l.entry ∗
    K ∗ (Early.State.mk r m).own cpu ∗ trap cpu vec ∗ F ∗
    (∀ v, Binary.resumeAt K cpu (after l c xs) (target r)
      iprop((Early.State.mk (result r v xs) m).own cpu ∗ trap cpu vec ∗ F)) ⊢ wpLoop cpu

end M0.Runtime.WriteStr
