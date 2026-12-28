import M0.Runtime.PadIntegral.Code
import M0.Runtime.LowerHex.Link

/-! Link the dispatch path and its two callers to the M0 layout.
Console.reservedCode checks all the decoded sites against the ELF. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped

set_option maxRecDepth 65536
set_option maxHeartbeats 5800000

def integralLayout : PadIntegral.Layout :=
  ⟨hexLayout.pad,hexLayout.pad+0xbc6,writerPC,⟨1,0xaea⟩⟩

def hexReturn := digitsPC + 64

def integralBytes : Binary.Snapshot :=
  [⟨(integralLayout.entry).toNat,70,0x06055f63028b151300a40c3302b5ea93fff50593917d02ab151301092b03c1d9892a8a3289b684ba843eec6ef06af466f862fc5ee0dae4d6e8d2eccef0caf4a6f8a2fc867119⟩,
   ⟨(integralLayout.entry+0xc0).toNat,36,0xaea080e700001097874e86d2865685ca855a0089390300093b03fbac69e301495d034a01⟩,
   ⟨(integralLayout.helper).toNat,26,0x00b60a6389aa55fd892e84b6843ae44ee84aec26f022f4067179⟩,
   ⟨(integralLayout.helper+0x2a).toNat,4,0x3303cc89⟩,
   ⟨(integralLayout.helper+0x44).toNat,18,0x65108082614569a2694264e2740270a24501⟩,
   ⟨(integralLayout.entry+0xe4).toNat,4,0x4505c155⟩,
   ⟨(integralLayout.entry+0x188).toNat,42,0x4609830261096de27d027ca27c427be26b066aa66a4669e6790674a6744670e6862285a6855a01893303⟩,
   ⟨hexReturn.toNat,8,0x11018082610560e2⟩,
   ⟨(rangePC+0x34).toNat,4,0xa00dc901⟩,
   ⟨(rangePC+0x44).toNat,20,0xc51996824609ec558593000185976d946008640c⟩,
   ⟨(rangePC+0x56).toNat,4,0x4505c519⟩,
   ⟨(rangePC+0x64).toNat,14,0x00064e630084851302659613480c⟩,
   ⟨(rangePC+0x8a).toNat,18,0x1583006700010317610564a2644260e285a2⟩]

def integralCode : PadIntegral.Code where
  enter := rv_sites% integralBytes [integralLayout.entry,integralLayout.entry+0x46]
  call := rv_sites% integralBytes [integralLayout.entry+0xc0,integralLayout.entry+0xe4]
  helper := rv_sites% integralBytes [integralLayout.helper,integralLayout.helper+0x1a] ++
    rv_sites% integralBytes [integralLayout.helper+0x2a,integralLayout.helper+0x2c] ++
    rv_sites% integralBytes [integralLayout.helper+0x44,integralLayout.helper+0x54]
  finish := rv_sites% integralBytes [integralLayout.entry+0xe4,integralLayout.entry+0xe6] ++
    rv_sites% integralBytes [integralLayout.entry+0x188,integralLayout.entry+0x1b0]

theorem integralLinked : PadIntegral.Linked integralLayout integralCode := by
  constructor <;> kernel_rfl

def hexExit : List Site := rv_sites% integralBytes [hexReturn,hexReturn+6]
def toDots : List Site := rv_sites% integralBytes [rangePC+0x34,rangePC+0x36] ++
  rv_sites% integralBytes [rangePC+0x44,rangePC+0x56]
def toRangeEnd : List Site := rv_sites% integralBytes [rangePC+0x56,rangePC+0x58] ++
  rv_sites% integralBytes [rangePC+0x64,rangePC+0x72] ++
  rv_sites% integralBytes [rangePC+0x8a,rangePC+0x9c]

def integralPath := integralCode.sites ++ (hexExit ++ (toDots ++ toRangeEnd))

end M0.Runtime.Format.Console
