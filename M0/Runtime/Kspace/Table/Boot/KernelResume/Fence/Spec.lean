import M0.Runtime.Kspace.Table.Boot.KernelResume.Switch.Link
import MachCSL.Supervisor.BootFetch.Translate
import MachCSL.Supervisor.BootFetch.Asid

/-! Both fences are fetched from the same replacement image page.
SFENCE.VMA x0,a1 preserves global hits. SFENCE.VMA x0,x0 releases
all S-stage hits while leaving other translation stages alone. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Fence
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (fencePC flushPC finishPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

def select := rv_row% KA.tableActivateSnapshot [fencePC]
def full := rv_row% KA.tableActivateSnapshot [flushPC]
def rows : Binary.Code := [(fencePC,select),(flushPC,full)]

def vpn := PagingMode.sv48.vpnOf fencePC
def ppn := Tree.ppn (phys fencePC)

def Clean (tlb : Tlb) : Prop :=
  ∀ i : Fin 64, ∀ e, tlb[i.val] = some e → e.stage ≠ .S_Stage

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def token (cpu : CPU) (path : OwnedPath) (a d : BitVec 1) : IProp GF :=
  BootFetch.token cpu .sv48 path vpn ppn a d

def cleared (cpu : CPU) (path : OwnedPath) (a d : BitVec 1) : IProp GF := iprop%
  ctxTok cpu curCtx ∗ path.ptrs vpn 3 ∗
  ∃ a' tlb, bytesPointsTo (path.addr vpn 0) 8 (.own 1) (BootFetch.word ppn a' d) ∗
    Register.tlb ↦ᵣ[cpu] tlb ∗ ⌜(a' = a ∨ a' = 1) ∧ Clean tlb⌝

def contract (cpu : CPU) (cfg : MConf) (s : State) (path : OwnedPath) (a d : BitVec 1) : Prop :=
  Binary.transition phys (token (GF := GF) cpu path a d) (cleared cpu path a d) cpu cfg
    fencePC (s.own cpu) rows finishPC (s.own cpu)

end M0.Runtime.Kspace.Table.Boot.KernelResume.Fence
