import M0.Runtime.FrameAllocator.Insert.Code

/-! The same lazy list-ID allocation appears when probing a list and
when pushing onto it. Only address materialization and the branch to
the exhausted-ID handler differ. -/
namespace M0.Runtime.FrameAllocator.ListId
open MachCSL M0.Early M0.Bare

inductive Phase where
  | probe
  | insert

def entry : Phase → PAddr
  | .probe => Insert.entry + 0xaa
  | .insert => Insert.entry + 0x148

def amoPC (q : Phase) := entry q + 10
def checkPC (q : Phase) := entry q + 14
def exitPC (q : Phase) := entry q + 22
def failOff : Phase → BitVec 13
  | .probe => 0x1f2
  | .insert => 0x1b6

def window : Binary.Snapshot :=
  [⟨(entry .probe).toNat,26,0x9f63ec101ec6e963828556f500d6362f468508c6061300038617⟩,
   ⟨(entry .insert).toNat,26,0xfc90ed101ac6eb63828556f500d6362f4685fee6061300038617⟩]

def setup : Phase → List Site
  | .probe => rv_sites% window [entry .probe,amoPC .probe]
  | .insert => rv_sites% window [entry .insert,amoPC .insert]

def amo : Phase → Row
  | .probe => rv_row% window [amoPC .probe]
  | .insert => rv_row% window [amoPC .insert]

def check : Phase → List Site
  | .probe => rv_sites% window [checkPC .probe,exitPC .probe]
  | .insert => rv_sites% window [checkPC .insert,exitPC .insert]

def rows (q : Phase) := code (setup q) ++ [(amoPC q,amo q)] ++ code (check q)

theorem size (q : Phase) : (rows q).length = 7 ∧ ((rows q).map Prod.fst).Nodup := by
  cases q <;> decide +kernel

end M0.Runtime.FrameAllocator.ListId
