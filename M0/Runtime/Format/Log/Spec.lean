import M0.Runtime.Format.Return

/-! ABI of the two linked range logs. An invocation starts with
the level, empty slice and nested arguments in the caller's own
stack. The live translation resource can include a modified tree. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r u : RegMap} {xs ys : Bytes} {m : Memory} {d : LogSite} {base limit w v : PAddr}

structure Session (cpu : CPU) (c : MConf) (K : IProp GF) (vec : PAddr) (F : IProp GF)
    (img : Image) : Prop where
  access : ∀ conf, Config (GF := GF) conf → Mapped.Access cpu conf K
  service : Sbi.Service cpu vec F
  direct : BitVec.extractLsb' 0 2 vec = 0#2
  cfg : Config (GF := GF) c
  ready : Sbi.Ready c
  same : Sbi.post c requestPC = c
  code : Linked img

structure Literals (img : Image) (d : LogSite) : Prop where
  body : Body img d
  flags : FlagBytes img d
  ending : EndBytes img d

structure Header (d : LogFrame) (r : RegMap) (xs : Bytes) (m : Memory) : Prop where
  ra : r.get 1 = loggedPC
  sp : r.get 2 = d.caller
  out : r.get 10 = KA.serialPort+2
  table : r.get 11 = vtable
  fmt : r.get 12 = formatString
  array : r.get 13 = d.caller+40
  args : LogArgs d (Node.Cpus.memory xs m)

structure Args (d : LogSite) (base limit : PAddr) (r : RegMap) (xs : Bytes) (m : Memory) : Prop
    extends Header d r xs m where
  pair : read xs (payloadOff d) 8 = messageAt d ∧ read xs (payloadOff d+8) 8 = d.array
  range : RangeArg d (Node.Cpus.memory xs m)
  start : Report.Word (Node.Cpus.memory xs m) (physical (rangeAddr d)) 8 base
  stop : Report.Word (Node.Cpus.memory xs m) (physical (rangeAddr d+8)) 8 limit

structure Done (d : LogFrame) (r : RegMap) (xs : Bytes) (u : RegMap) (ys : Bytes) :
    Prop extends Returned r u d.caller where
  gp : u.get 3 = r.get 3
  s10 : u.get 26 = r.get 26
  s11 : u.get 27 = r.get 27
  above : ∀ j, d.top ≤ j → ys j = xs j

end M0.Runtime.Format.Console.Log
