import M0.Runtime.Format.Unlock.Proof

/-! The release fence, byte store and stack loads use only the logger
exit's nine sites from the linked image. -/
namespace M0.Runtime.Format.Console.Unlock
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {r : RegMap} {ys : Bytes} {m : Memory} {b : BootConfig}

theorem valid (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    (bank : Allocation.imageBank.Within machine.ram)
    (sp : r.get 2 = logSP) (gp : bootGP r) (port : r.get 8 = KA.serialPort)
    (disabled : r.get 9 = 0) (limit : r.get 18 = b.limit) (status : r.get 10 = 0)
    (sep : View.separated (Node.Cpus.memory ys m))
    (serial : Report.Word (Node.Cpus.memory ys m) Rust.serialPA 4 0x102)
    (ra : read ys 0x3de8 8 = resumePC) :
    (contract (GF := GF) cpu b r ys m).Valid phys (T cpu) cpu cfg := by
  obtain ⟨proof,post⟩ := run sp gp port disabled limit status sep serial ra
  have path := Early.run_pathIn bank cpu cfg hc _ _ _ _ _ proof
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path
  · iintro H; iexact H
  iintro H
  iframe H
  ipureintro
  exact post

end M0.Runtime.Format.Console.Unlock
