import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions.Call

/-! Compose the tag scan and interval request at the first match.
Neither the number of rows nor the matched index is fixed here. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open M0.Regions.Normalize
open PadIntegral (Read)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {s t u v z : State} {a lo hi : PAddr}
    {n i j : Nat} {rs : List Region} {m : Memory}

open DirectMap.Next (forward mask covered order)
variable {d : Nat} {pa len offset bytes : PAddr}

theorem Called.ofSearch (out : Called t u d pa len offset) (hit : Post s t n i) :
    Called s u d pa len offset := by
  refine { out with keeps := ?_, writes := ?_ }
  · intro k other
    rw [out.keeps k other]
    apply hit.keeps
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other ⊢
    exact ⟨other.2.2.1,other.2.2.2.1,other.2.2.2.2.1,other.2.2.2.2.2.1⟩
  rw [← hit.mem]
  exact out.writes

theorem executeReady (h : Ready s.mem n i) (found : i < n) (row : KernelRow s.mem i pa len offset)
    (room : Cursor.Room d) (stack : s.regs.get 2 = Stack.addr d) (space : Walk.StackSpace s.mem) :
    ∃ u, Route (sites ++ cursorSites) entry s exitPC u ∧ Called s u d pa len offset := by
  obtain ⟨t,path,out⟩ := execute h
  rw [target,ite_eq_left found] at path
  have req : Request t d i pa len offset :=
    ⟨room,(out.keeps 2 (by decide)).trans stack,by rw [out.mem]; exact space,out.cursor found,
      by rw [out.mem]; exact row⟩
  obtain ⟨u,via,done⟩ := cursorExecute req
  exact ⟨u,path.append via,done.ofSearch out⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runCursor (h : Request s d i pa len offset) :
    ∃ t, Binary.path phys K cpu cfg foundPC (s.own cpu) cursorRows exitPC (t.own cpu) ∧
      Called s t d pa len offset := by
  obtain ⟨t,path,out⟩ := cursorExecute h
  exact ⟨t,path.path cpu hc image access,out⟩

theorem validCursor (h : Request s d i pa len offset) :
    (cursorContract (GF := GF) cpu s d pa len offset).Valid phys K cpu cfg :=
  Route.valid cpu hc image access (cursorExecute h)

theorem runReady (h : Ready s.mem n i) (found : i < n) (row : KernelRow s.mem i pa len offset)
    (room : Cursor.Room d) (stack : s.regs.get 2 = Stack.addr d) (space : Walk.StackSpace s.mem) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) kernelRows exitPC (t.own cpu) ∧
      Called s t d pa len offset := by
  obtain ⟨t,path,out⟩ := executeReady h found row room stack space
  exact ⟨t,path.path cpu hc image access,out⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Regions
