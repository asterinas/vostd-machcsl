import M0.Runtime.Allocation.Spill.Adjacent
import M0.Runtime.Allocation.Source
import M0.Runtime.Metadata.Execute

/-! Crossing the allocator split preserves the metadata scan inputs.
The same linked frameMeta function then reaches the first formatter call. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL M0.Early

variable {b : BootConfig} {l : Layout b} {m : Memory} {s : State}

theorem AtMeta.frame (h : AtMeta l m s) : MetadataFrame m s.mem :=
  ⟨h.shape,fun word safe => h.keep word safe.1 safe.2⟩

theorem AtMeta.logEntry (v : l.Valid) (h : AtMeta l m s) (space : Space b m)
    (fixed : Fixed b m) (rs : Report.Regions b m) :
    ∃ t, program.run b.ram KA.frameMeta s 57 = some (KA.fmtWrite,t) ∧
      Metadata.End b t ∧ Metadata.Retains s.mem t.mem :=
  Metadata.finish v.plan.layout h.link h.stack h.gp (h.frame.source space fixed rs)

end M0.Runtime.Allocation.Spill
