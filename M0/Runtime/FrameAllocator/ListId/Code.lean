import M0.Code.Advance
import M0.Code.AllocatorImage
import M0.Runtime.FrameAllocator.Insert.Code

/-! The same lazy list-ID allocation appears when probing a list and
when pushing onto it. Only address materialization and the branch to
the exhausted-ID handler differ. -/
namespace M0.Runtime.FrameAllocator.ListId
open MachCSL M0.Early M0.Bare

inductive Phase where
  | probe
  | insert

def probeEntry := rv_next% Insert.entry [62]
def insertEntry := rv_next% Insert.entry [121]

def entry : Phase → PAddr
  | .probe => probeEntry
  | .insert => insertEntry

def amoPC : Phase → PAddr
  | .probe => rv_next% probeEntry [3]
  | .insert => rv_next% insertEntry [3]

def checkPC : Phase → PAddr
  | .probe => rv_next% probeEntry [4]
  | .insert => rv_next% insertEntry [4]

def shiftPC : Phase → PAddr
  | .probe => rv_next% probeEntry [5]
  | .insert => rv_next% insertEntry [5]

def branchPC : Phase → PAddr
  | .probe => rv_next% probeEntry [6]
  | .insert => rv_next% insertEntry [6]

def exitPC : Phase → PAddr
  | .probe => rv_next% probeEntry [7]
  | .insert => rv_next% insertEntry [7]

def failPC : Phase → PAddr
  | .probe => rv_next% Insert.entry [251]
  | .insert => rv_next% Insert.entry [281]

def failOff (q : Phase) : BitVec 13 := (failPC q - branchPC q).truncate 13

def setup : Phase → List Site
  | .probe => rv_sites% KA.allocatorSnapshot [entry .probe,amoPC .probe]
  | .insert => rv_sites% KA.allocatorSnapshot [entry .insert,amoPC .insert]

def amo : Phase → Row
  | .probe => rv_row% KA.allocatorSnapshot [amoPC .probe]
  | .insert => rv_row% KA.allocatorSnapshot [amoPC .insert]

def check : Phase → List Site
  | .probe => rv_sites% KA.allocatorSnapshot [checkPC .probe,exitPC .probe]
  | .insert => rv_sites% KA.allocatorSnapshot [checkPC .insert,exitPC .insert]

def rows (q : Phase) := code (setup q) ++ [(amoPC q,amo q)] ++ code (check q)

theorem size (q : Phase) : (rows q).length = 7 ∧ ((rows q).map Prod.fst).Nodup := by
  cases q <;> decide +kernel

end M0.Runtime.FrameAllocator.ListId
