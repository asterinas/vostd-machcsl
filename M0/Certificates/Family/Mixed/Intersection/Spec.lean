import M0.Certificates.Family.Induction

/-! One enabled CPU intersects two 64-bit global extension words.
The check quantifies over both incoming words. An arbitrary number
of distinct ISA sets can therefore share one proof at a call site. -/
namespace M0.Runtime.Reloc.Feature.Mixed.Intersection
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Family

set_option maxHeartbeats 4800000
set_option maxRecDepth 32768

/-- A symbolic AND may contain an open input word. Leave the result
unforced so reduction does not split on its numerical value. The
equivalence proof uses the same instruction and register decoder. -/
def immediate (d : Data) (pc npc : PAddr) (s : Model) : Act → Option (PAddr × Model)
  | .core (.simple (.and rd rs rt)) =>
    if rd ≠ 0 then
      ((s.regs.get rs).band (s.regs.get rt)).map fun x => (npc,⟨s.regs.set rd x,s.cells⟩)
    else none
  | op => Reloc.act d pc npc s op

def atSite (h : Mask) (d : Data) (q : PAddr × Model) (i : Site) : Option (PAddr × Model) :=
  if q.1 = i.pc ∧ permits h q.2 i.act = true then immediate d i.pc (i.row.npc i.pc) q.2 i.act
  else none

def firstBlock (h : Mask) (d : Data) (c : Cut) : Option Cut := do
  let b ← program.lookup c.pc
  let xs ← b.sites
  let (pf,t) ← xs.foldlM (atSite h d) (c.pc,c.model)
  return Cut.freeze pf t

def transition (img : Image) (src : File) (c : Cut) (ms : Masks) : Option Cut := do
  let u ← firstBlock (scanMask src) (Feature.data img src) (masked c ms)
  Counter.nextCut img src u

/-- Missing properties jump straight to the counter. No word is
stored. The neutral element expresses this case as an intersection. -/
def counterOnly := rv_pc% KA.extensionInit [602]
def neutral : Masks := ⟨BitVec.allOnes 64,BitVec.allOnes 64⟩

def contribution (cpu incoming : Masks) :=
  if cpu = neutral then incoming else cpu.meet incoming

/-- The two cursor facts precede the incoming words if unchanged,
or the four stores in reverse order if the CPU supplied a mask.
The checked equation below verifies the actual stack order. -/
def arrival (c : Cut) (ms : Masks) (unchanged : Bool) :=
  let stores : Cells := if unchanged then ms.cells else
    [⟨0x3cf8,8,.lit ms.high⟩,⟨0x3ce0,8,.lit ms.high⟩,
    ⟨0x3cf0,8,.lit ms.low⟩,⟨0x3cd8,8,.lit ms.low⟩]
  {c with cells := c.cells.take 2 ++ stores ++ c.cells.drop 2}

def Valid (img : Image) (src : File) (tail resume : Cut) (cpu : Masks) :=
  ∀ incoming, transition img src tail incoming =
    some (arrival resume (contribution cpu incoming) (tail.pc == counterOnly))

end M0.Runtime.Reloc.Feature.Mixed.Intersection
