import MachCSL.WpBlockLRSC
import M0.Boot.Paging.Token

/-! A dynamic descriptor slot can be reached from both the load and
the store side with the current translation resources. -/
namespace M0.Runtime.Metadata.Claim
open MachCSL LeanRV64D Iris M0.Mapped

structure Dynamic [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (cfg : MConf) (K : IProp GF) (va pa : PAddr) : Prop where
  aligned : va.toNat % 8 = 0
  ram : inRam pa 8
  physical : pa.toNat % 8 = 0
  load : transSpecA cpu cfg K va (.Load .Data) pa
  store : transSpecA cpu cfg K va (.Store .Data) pa

end M0.Runtime.Metadata.Claim
