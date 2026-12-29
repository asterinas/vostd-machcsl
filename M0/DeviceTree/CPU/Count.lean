import M0.DeviceTree.CPU.Reject
import M0.DeviceTree.CPU.Result

/-! Connect a child returned by the FDT iterator to the actual compiled
counting loop. The two status paths carry different increments and use
the same cursor. A negative result here means an explicitly failed CPU. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped
open M0.Runtime.Allocation.Processors

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
  {i : Input machine dt pa fw} {img : Image} {m : Memory}

theorem Child.Cursor.keep {st s : Bytes} {parent pos : Nat}
    (cur : Child.Cursor st pa dt 0x3db0 parent pos)
    (safe : Allocation.Processors.Iterator.Kept st s) :
    Child.Cursor s pa dt 0x3db0 parent pos := by
  refine ⟨safe.slice cur.current, safe.flag.trans cur.active, ?_, ?_, ?_⟩
  · exact (safe.word _ _ (by decide) (by decide)).trans cur.tree
  · exact (safe.word _ _ (by decide) (by decide)).trans cur.outer.ptr
  exact (safe.word _ _ (by decide) (by decide)).trans cur.outer.len

def countable (img : Image) (dt : File) (s : Child.Step) (ok : Bool) : Bool :=
  (cpuName dt (s.name dt) s.length || Classify.check img dt (s.name dt) s.length true) &&
    cpuKey img &&
    (if ok then acceptsCpu img dt s.props else rejectsCpu img dt s.props)

theorem Files.countChild (f : Files i img m) (p : Allocation.Plan i.config allowHigh)
    (first ok : Bool) (n : Nat) (s : Child.Step) {r t : RegMap} {st u : Bytes}
    (res : Child.Result (Child.counting first) s pa dt r t st u)
    (sp : t.get 2 = Allocation.Processors.sp)
    (pre : if first then n = 0 ∧ bootGP t ∧ Held i.config (Node.Cpus.memory u (Node.blob pa dt :: m))
      else Live t n ∧ Traversal i.config (Node.Cpus.memory u (Node.blob pa dt :: m)))
    (yes : countable img dt s ok = true) :
    ∃ k v w, program.run i.config.ram (Child.counting first).ret
        (Stack.frame t u (Node.blob pa dt :: m)) k =
      some (KA.fdtChild,Stack.frame v w (Node.blob pa dt :: m)) ∧
      AtNext i.config (n+ok.toNat) (Node.blob pa dt :: m) v w u := by
  simp only [countable,Bool.and_eq_true] at yes
  obtain ⟨⟨name,key⟩,status⟩ := yes
  have h : HasChild u pa dt s.props (s.name dt) s.length :=
    ⟨⟨res.tree,res.fields⟩,res.name,res.length⟩
  have result := f.child name key h
  cases first with
  | false =>
    change Live t n ∧ Traversal _ _ at pre
    cases ok with
    | false =>
      obtain ⟨info⟩ := f.failInfo (j := s.props) status
      exact info.more p pre.1 pre.2 result
    | true =>
      obtain ⟨info⟩ := f.info (j := s.props) status
      exact info.more p pre.1 pre.2 result
  | true =>
    change n = 0 ∧ bootGP t ∧ Held _ _ at pre
    obtain ⟨rfl,gp,held⟩ := pre
    cases ok with
    | false =>
      obtain ⟨info⟩ := f.failInfo (j := s.props) status
      exact info.first p sp gp held result
    | true =>
      obtain ⟨info⟩ := f.info (j := s.props) status
      exact info.first p sp gp held result

end M0.Runtime.Reloc
