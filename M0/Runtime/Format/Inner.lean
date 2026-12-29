import M0.Runtime.FrameAllocator.Feed.Code
import M0.Runtime.Format.Nested
import Batteries.Tactic.OpenPrivate

/-! One level deeper in the formatter. This time the leading tag
is a short literal length. The call reuses the writer and the loop. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)
open private M0.Runtime.Format.skip from M0.Runtime.Format.Argument

set_option maxHeartbeats 6200000
set_option maxRecDepth 65536

def innerSP (d : LogSite := .metadata) := Layer.sp d .inner
def messageAt : LogSite → PAddr
  | .metadata => Metadata.message
  | .allocator => FrameAllocator.Feed.Log.formatPtr

def messageLen : LogSite → Nat
  | .metadata => 48
  | .allocator => 37

def firstByte : LogSite → BitVec 8
  | .metadata => 0x49
  | .allocator => 0x41

def tagAt (d : LogSite) := messageAt d + BitVec.ofNat 64 (messageLen d + 1)

def innerSites : List Site := rv_sites% KA.formatSnapshot [(rv_pc% KA.fmtWrite [40]),literalPC]
def innerPath := entrySites ++ (tags ++ (innerSites ++ writer))

def innerSaved (r : RegMap) (st : Bytes) (d : LogSite := .metadata) :=
  Layer.spill d .inner r st
def innerRegs (r : RegMap) (d : LogSite := .metadata) := Layer.regs d .inner r

def innerTag (r : RegMap) (d : LogSite := .metadata) :=
  let s := (((innerRegs r d).set 20 (BitVec.ofNat 64 (messageLen d))).set 23 0).set 21 writerPC
  (((s.set 22 0x80).set 10 0x60000000).set 24 0xc0).set 25 0x60000020

def innerCall (r : RegMap) (d : LogSite := .metadata) :=
  let n := BitVec.ofNat 64 (messageLen d)
  let s := (((innerTag r d).set 10 (n <<< 56)).set 19 (messageAt d + 1)).set 10 (KA.serialPort+2)
  ((s.set 11 (messageAt d + 1)).set 12 n).set 1 literalPC

def innerRequest (r : RegMap) (d : LogSite := .metadata) :=
  WriteStr.requestAt (innerCall r d) (messageAt d + 1) (BitVec.ofNat 64 (messageLen d)) (firstByte d)

variable {img : Image} {st : Bytes} {rest : Memory} {r : RegMap}

theorem innerEntry (d : LogSite) (sp : r.get 2 = localSP d) (a0 : r.get 10 = KA.serialPort+2)
    (a1 : r.get 11 = vtable) (a3 : r.get 13 = d.array) :
    Early.run KA.fmtWrite (frame r st rest) entrySites Allocation.imageBank =
      some (tagPC,frame (innerRegs r d) (innerSaved r st d) rest) :=
  by cases d <;> exact Layer.run _ .inner sp a0 a1 a3

theorem innerSelect (d : LogSite) (arg : r.get 12 = messageAt d) (data : Tables img)
    (size : Literal img (messageAt d) 1 (BitVec.ofNat 8 (messageLen d))) (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run tagPC (frame (innerRegs r d) st rest) (tags ++ innerSites) Allocation.imageBank =
      some (writerPC,frame (innerCall r d) st rest) := by
  have step : Early.run tagPC (frame (innerRegs (r.set 12 (messageAt d)) d) st rest)
      (tags ++ innerSites) Allocation.imageBank =
      some (writerPC,frame (innerCall (r.set 12 (messageAt d)) d) st rest) := by
    dsimp only [tags,List.cons_append,List.nil_append]
    rw [load .lbu 20 12 0 (messageAt d) (rv_pc% KA.fmtWrite [18]) (size.word ro),
      M0.Runtime.Format.skip (rv_pc% KA.fmtWrite [19]) (ok := by intro; cases d <;> kernel_rfl),Node.core (rv_pc% KA.fmtWrite [20]) 23 0,
      load .ld 21 9 24 (vtable+24) (rv_pc% KA.fmtWrite [21]) (data.writer.word ro)]
    show Early.run _ _ _ _ = some _
    cases d <;> kernel_rfl
  rw [set_known _ _ _ arg] at step
  exact step

theorem innerWriter (d : LogSite) (r : RegMap) (first : Literal img (messageAt d+1) 1 (firstByte d))
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run writerPC (frame (innerCall r d) st rest) writer Allocation.imageBank =
      some (requestPC,frame (innerRequest r d) st rest) := by
  exact WriteStr.startAt (p := (messageAt d+1)) (n := BitVec.ofNat 64 (messageLen d)) (r := innerCall r d) (bank := Allocation.imageBank)
    (m := Node.Cpus.memory st rest) (x := (firstByte d))
    (by kernel_rfl) (by kernel_rfl) (by cases d <;> decide) (by cases d <;> decide +kernel) (first.word ro)

theorem innerLive (r : RegMap) (d : LogSite := .metadata) :
    Live literalPC (innerRequest r d) (messageAt d+1) (tagAt d) (firstByte d) := by
  constructor <;> cases d <;> kernel_rfl

end M0.Runtime.Format.Console
