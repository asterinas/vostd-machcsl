import M0.Layout.AddressPair
import M0.Boot.Paging.BssLoop
import MachCSL.WpSmodeTail

/-! Link the zeroing loop to the supervisor entry and the jump to Rust.
The setup begins just after the AUIPC used by the paging-switch proof. -/
namespace M0.Bss
open MachCSL LeanRV64D Iris Iris.BI M0.Bare M0.Mapped M0.Mapped.AddressPair

set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

def startPair : Pair := ⟨highRow, rv_row% KA.snapshot [(rv_pc% KA.bsp_boot_virt [1])]⟩
def endPair : Pair := ⟨rv_row% KA.snapshot [(rv_pc% KA.bsp_boot_virt [2])],
                       rv_row% KA.snapshot [(rv_pc% KA.bsp_boot_virt [3])]⟩
def gpPair : Pair := ⟨rv_row% KA.snapshot [KA.bsp_zero_bss_end],
                      rv_row% KA.snapshot [(rv_pc% KA.bsp_zero_bss_end [1])]⟩
def rustPair : Pair := ⟨rv_row% KA.snapshot [(rv_pc% KA.bsp_zero_bss_end [2])],
                        rv_row% KA.snapshot [(rv_pc% KA.bsp_zero_bss_end [3])]⟩
def jump : Row := rv_row% KA.snapshot [(rv_pc% KA.bsp_zero_bss_end [4])]

structure Links (l : KernelLayout) : Prop extends Placement l where
  lower : Placed startPair l.high l.bssStart
  upper : Placed endPair (l.high + 8) l.bssEnd
  fallthrough : l.high + 8 + 8 = l.bssLoop
  gp : Placed gpPair l.bssExit l.cpuLocal
  rust : Placed rustPair (l.bssExit + 8) l.riscvBoot
  fetch : CodeRange (l.bssExit + 8 + 8) 4
  alignedTarget : jumpPc l.riscvBoot = l.riscvBoot

theorem linked : Links KA.linked := by
  constructor
  · exact here
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · decide +kernel
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  · constructor <;> decide +kernel
  · decide +kernel

def setupAt (l : KernelLayout) : Switch.Code :=
  [(l.high + 4, startPair.lo)] ++ AddressPair.rows endPair (l.high + 8)
def exitAt (l : KernelLayout) : Switch.Code :=
  AddressPair.rows gpPair l.bssExit ++ AddressPair.rows rustPair (l.bssExit + 8) ++
  [(l.bssExit + 8 + 8, jump)]
def rowsAt (l : KernelLayout) := setupAt l ++ loopAt l.bssLoop ++ exitAt l

def rustState (l : KernelLayout) (r : RegMap) :=
  ((cursor l r l.bssEnd).set 3 l.cpuLocal).set 5 l.riscvBoot

namespace Links
variable [platform : Board] [BootWindow]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) {l : KernelLayout} (loc : Links l)

include hc loc

theorem enter (r : RegMap) (h : r.get 5 = intermediate startPair l.high) :
    path (GF := GF) cpu c (l.high + 4) (gprFile cpu r) (setupAt l)
      l.bssLoop (gprFile cpu (cursor l r l.bssStart)) := by
  have ha := complete cpu hc (d := 5) ⟨rfl,rfl,rfl,rfl,by decide⟩ loc.lower r h
  have hb := materialize cpu hc (d := 6) ⟨rfl,rfl,rfl,rfl,by decide⟩ loc.upper (r.set 5 l.bssStart)
  rw [loc.fallthrough, RegMap.set_comm _ 5 6 _ _ (by decide)] at hb
  exact ha.append hb

theorem leave (r : RegMap) :
    path (GF := GF) cpu c l.bssExit (gprFile cpu (cursor l r l.bssEnd)) (exitAt l)
      l.riscvBoot (gprFile cpu (rustState l r)) := by
  have ha := materialize cpu hc (d := 3) ⟨rfl,rfl,rfl,rfl,by decide⟩ loc.gp (cursor l r l.bssEnd)
  have hb := materialize cpu hc (d := 5) ⟨rfl,rfl,rfl,rfl,by decide⟩ loc.rust
    ((cursor l r l.bssEnd).set 3 l.cpuLocal)
  have ht := execSpecF_tail (GF := GF) cpu (DFrac.own 1) c false hc.hok.1 (l.bssExit + 8 + 8)
    (jump.npc (l.bssExit + 8 + 8)) 0#12 5 (rustState l r)
  rw [show (rustState l r).get 5 = l.riscvBoot by rfl, show BitVec.signExtend 64 0#12 = 0#64 by
    decide, BitVec.add_zero, loc.alignedTarget] at ht
  refine (ha.append hb).append ?_
  exact step hc (ht.frameL _) (done cpu _ _ _) (loc.fetch.start (by decide))

theorem toRust (r : RegMap) (h : r.get 5 = intermediate startPair l.high)
    (bytes : Nat → BitVec 8) :
    path (GF := GF) cpu c (l.high + 4)
      iprop(gprFile cpu r ∗ region (l.phys l.bssStart) bytes l.bssSize)
      (rowsAt l) l.riscvBoot
      iprop(gprFile cpu (rustState l r) ∗ region (l.phys l.bssStart) (fun _ => 0) l.bssSize) :=
  (((enter cpu hc loc r h).frame _).append
    (Placement.allBytes cpu hc r loc.toPlacement bytes)).append ((leave cpu hc loc r).frame _)

end Links
end M0.Bss
