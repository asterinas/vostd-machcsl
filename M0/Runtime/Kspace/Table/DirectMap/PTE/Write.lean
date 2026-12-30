import M0.Runtime.Kspace.Table.Enter.Store
import M0.Runtime.Early.ByteRanges
import M0.Code.TableInstallImage
import M0.Code.TableReplaceImage

/-! The leaf store has precisely the operands already verified for
the parent link store. Derive its effect using the two independently
decoded sites. Only the fall-through PC changes. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Write
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

def entry := rv_pc% KA.pteReplace [200]
def exitPC := rv_pc% KA.pteReplace [201]
def store := rv_row% KA.tableInstallSnapshot [entry]
def sites := rv_sites% KA.tableInstallSnapshot [entry,exitPC]
def rows := [(entry,store)]

variable {s t : State} {bank : RamBank} {a v : PAddr} {i : Nat}

theorem relocate {pc npc start stop : PAddr} {xs ys : List Site} {op : Store}
    {base src : Reg} {off : BitVec 12}
    (run : Early.run pc s xs bank = some (npc,t))
    (fromSite : xs.map Site.instruction = [⟨pc,npc,.store op base src off⟩])
    (toSite : ys.map Site.instruction = [⟨start,stop,.store op base src off⟩]) :
    Early.run start s ys bank = some (stop,t) := by
  rw [Instruction.project,fromSite,Instruction.execute,ite_eq_left rfl,Act.run] at run
  rw [Instruction.project,toSite,Instruction.execute,ite_eq_left rfl,Act.run]
  cases result : op.run base src off s bank <;>
    simp [result,Instruction.execute] at run ⊢
  exact run

def updated (f : Bytes) (i : Nat) (v : PAddr) : Bytes := write f (8 * i) 8 v

theorem selected (f : Bytes) (i j : Nat) (v : PAddr) :
    Table.Enter.selected (updated f i v) j = if j = i then v else Table.Enter.selected f j := by
  split
  · subst j; exact readBack f (8 * i) 8 v
  exact readDisjoint f (8 * i) 8 (8 * j) 8 v (by omega)

theorem execute (region : Memset.Region bank a 4096) (hi : i < 512)
    (address : s.regs.get 11 = direct (wordAt a i)) (value : s.regs.get 10 = v) (f : Bytes) :
    Early.run entry (Memset.lend s a 4096 f) sites bank =
      some (exitPC,Memset.lend s a 4096 (updated f i v)) :=
  relocate (op := .sd) (base := 11) (src := 10) (off := 0)
    (Table.Enter.storeRun region hi address value f) (by kernel_rfl) (by kernel_rfl)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Mapped.Access cpu cfg K)
    (ram : bank.Within machine.ram)

def contract (cpu : CPU) (s : State) (a : PAddr) (i : Nat) (v : PAddr) (f : Bytes) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := iprop% s.own cpu ∗ block a 4096 f
  post := iprop% s.own cpu ∗ block a 4096 (updated f i v)

include hc access ram

theorem run (region : Memset.Region bank a 4096) (hi : i < 512)
    (address : s.regs.get 11 = direct (wordAt a i)) (value : s.regs.get 10 = v) (f : Bytes) :
    Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 f) rows exitPC
      iprop(s.own cpu ∗ block a 4096 (updated f i v)) :=
  Table.Enter.lendPath cpu hc access ram (execute region hi address value f)

theorem valid (region : Memset.Region bank a 4096) (hi : i < 512)
    (address : s.regs.get 11 = direct (wordAt a i)) (value : s.regs.get 10 = v) (f : Bytes) :
    (contract (GF := GF) cpu s a i v f).Valid phys K cpu cfg :=
  run cpu hc access ram region hi address value f

end M0.Runtime.Kspace.Table.DirectMap.PTE.Write
