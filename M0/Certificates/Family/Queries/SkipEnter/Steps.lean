import M0.Certificates.Family.Queries.SkipEnter.Spec

/-! Moves and loads with a known base. The value being moved can still
be a caller register or a relocatable pointer. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipEnter
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (Source Word BytesAt Writable addr add4 cancel4 storeStep)

set_option maxHeartbeats 4400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {sp cur p n : PAddr} {caller : Value} {j len : Nat}

theorem move {i : Site} {tail : List Site} {pc : PAddr}
    (rd rs : BitVec 5) (v : Value) (src : r.get rs = v := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .core (.simple (.add rd 0 rs)) := by kernel_rfl)
    (nz : rd ≠ 0 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd v,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind]; rfl
  have zero : (r.get 0).add v = some v := by
    change (Value.lit 0).add v = _
    cases v with
    | reg => rfl
    | lit x | ptr x => simp only [Value.add,show (0:PAddr) + x = x from BitVec.zero_add x]
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,Regs.core,Regs.simple,Regs.write,ite_eq_left nz,src,zero,Option.bind_some,
    Value.force_eq,Option.map_some]

theorem load {i : Site} {tail : List Site} {pc a : PAddr}
    (rd rs : BitVec 5) (off : BitVec 12) (v : Value)
    (base : r.get rs = .lit a) (read : fetch d cs .ld (.lit (a+off.signExtend 64)) = some v)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load .ld rd rs off := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd v,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind,permits,base]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,ite_eq_left nz,base,Value.add,read,bind,Option.bind]
  rfl

theorem byte {i : Site} {tail : List Site} {pc : PAddr}
    (op : Load) (rd base : BitVec 5) (off : BitVec 12) (x : Value)
    (h : Nop.byte mask d cs op (p + off.signExtend 64) x)
    (ptr : r.get base = .ptr p := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load op rd base off := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd x,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by
    rw [kind,permits]
    simp only [ptr,Value.add,decide_eq_true h.1]
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,ite_eq_left nz,ptr,Value.add,h.2,bind,Option.bind]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipEnter
