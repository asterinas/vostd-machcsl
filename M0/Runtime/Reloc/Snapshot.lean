import M0.DeviceTree.CPU.Enumeration
import M0.Runtime.Metadata.Boot

/-! Recover the original DTB, ELF read-only span and descriptor at the
processor call. Compare only bytes inside their extents. The simulation
transports every subsequent read or write back to the actual memory. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Snapshot
open View M0.Rust.PostFdt

def same (s t : Span) : Bool :=
  s.base == t.base && s.len == t.len && (List.range s.len).all fun j => s.bytes j == t.bytes j

theorem same_ok {s t : Span} (h : same s t = true) : Subspan s t ∧ area s = area t := by
  rcases s with ⟨a,n,u⟩
  rcases t with ⟨a',n',v⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨rfl,rfl⟩,eq⟩ := h
  exact ⟨Subspan.equal eq,rfl⟩

def data (pa : PAddr) (dt : File) (img : Image) (rest : Memory) : Memory :=
  ⟨initRoPA,initRoSize,roBytes img⟩ :: ⟨globalPA,56,Find.raw pa dt⟩ :: rest

def recover (pa : PAddr) (dt : File) (img : Image) (m : Memory) : Option (Bytes × Memory) :=
  match m with
  | head :: blob :: ro :: descriptor :: rest =>
    if head.base == initStackPA && head.len == initStackSize &&
        same (Node.blob pa dt) blob && same ⟨initRoPA,initRoSize,roBytes img⟩ ro &&
        same ⟨globalPA,56,Find.raw pa dt⟩ descriptor then some (head.bytes,rest)
    else none
  | _ => none

theorem recover_ok {pa : PAddr} {dt : File} {img : Image} {m rest : Memory} {st : Bytes}
    (sep : View.separated m) (h : recover pa dt img m = some (st,rest)) :
    let mem := Node.Cpus.memory st (Node.blob pa dt :: data pa dt img rest)
    mem.map area = m.map area ∧ simulation.rel mem m := by
  unfold recover at h
  split at h
  case h_2 => contradiction
  rename_i head blob ro desc tail
  split at h
  case isFalse => contradiction
  rename_i ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rcases head with ⟨addr,len,bytes⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨ha,hl⟩,hb⟩,hr⟩,hd⟩ := ok
  subst addr len
  obtain ⟨b,eb⟩ := same_ok hb
  obtain ⟨r,er⟩ := same_ok hr
  obtain ⟨d,ed⟩ := same_ok hd
  have shape : (Node.Cpus.memory bytes (Node.blob pa dt :: data pa dt img tail)).map area =
      (Span.mk initStackPA initStackSize bytes :: blob :: ro :: desc :: tail).map area := by
    simp only [Node.Cpus.memory,data,List.map_cons,eb,er,ed]
  exact ⟨shape,relate (by unfold View.separated; rw [shape]; exact sep) sep
    (Submem.cons (Subspan.refl _) (Submem.cons b (Submem.cons r (Submem.cons d (Submem.refl _)))))⟩

open Allocation Allocation.Processors

/-- Reconstruct the saved registers from their actual (split) stack slots.
The caller's link is still checked against the constant set by JAL. -/
def savedRegs (m : Memory) : RegMap := fun d =>
  match saved.find? (fun c => c.1 == d) with
  | none => 0
  | some c => ((Early.access (Processors.address c) 8 none m).map Prod.fst).getD 0

def Ready (b : BootConfig) (r : RegMap) (m : Memory) : Prop :=
  r.get 2 = Processors.sp ∧ bootGP r ∧ r.get 1 = (rv_pc% KA.processorCount [25]) ∧
  r.get 8 = Processors.sp + 0x40 ∧ r.get 10 = Processors.sp + 8 ∧ r.get 11 = KA.deviceTree ∧
  Contents b m ∧ Report.Regions b m ∧ Fixed b m ∧ Restores (pushed (savedRegs m)) m

instance (b : BootConfig) (r : RegMap) (m : Memory) : Decidable (Ready b r m) := by
  unfold Ready bootGP Restores
  infer_instance

theorem Ready.atCpus {b : BootConfig} {r : RegMap} {m : Memory}
    (h : Ready b r m) (space : Space b m) : AtCpus b ⟨r,m⟩ := by
  obtain ⟨sp,gp,link,src,out,tree,contents,regions,fixed,slots⟩ := h
  exact ⟨sp,gp,link,src,out,tree,⟨space,contents,regions,fixed⟩,savedRegs m,slots⟩

end Snapshot

end M0.Runtime.Reloc
