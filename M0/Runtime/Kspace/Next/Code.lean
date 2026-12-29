import M0.Runtime.Kspace.Record.Code
import M0.Runtime.Atomic

/-! From the page-table log return to the first read of the OSDK
frame allocator's CPU-local cache. Only the SIE-clear branch is taken. -/
namespace M0.Runtime.Kspace.Next
open MachCSL M0.Early M0.Bare

def entry := Record.exitPC
def newTable := entry + (-0x6000) + (-0x688)
def dispatchPC := newTable + 0x14
def allocator : PAddr := 0xffffffff80253e4a
def csrPC := allocator + 14
def testPC := allocator + 0x1c
def locatePC := allocator + 0x36
def exitPC := allocator + 0x4c

def window : Binary.Snapshot :=
  [⟨entry.toNat,8,0x978080e7ffffa097⟩,
   ⟨newTable.toNat,42,0x46059682660565856d946108650c2525051300018517f45ef85afc56e0d2e4cee8caeca6f0a2f4867159⟩,
   ⟨allocator.toNat,24,0x4509c4818889100024f38432e44ee84aec26f022f4067179⟩,
   ⟨testPC.toNat,6,0x00b57c636505⟩,
   ⟨locatePC.toNat,24,0x350399328e0962a60613586505130003761700037517890e⟩]

def caller := rv_sites% window [entry,entry+8]
def prologue := rv_sites% window [newTable,dispatchPC]
def dispatch := rv_sites% window [dispatchPC,newTable+40]
def allocate := rv_sites% window [allocator,csrPC]
def before := caller ++ prologue ++ dispatch ++ allocate
def csrRows : Switch.Code :=
  [(csrPC,rv_row% window [csrPC]),(csrPC+4,rv_row% window [csrPC+4]),
   (csrPC+6,rv_row% window [csrPC+6])]
def test := rv_sites% window [testPC,testPC+6]
def locate := rv_sites% window [locatePC,exitPC]
def after := test ++ locate
def rows := code before ++ csrRows ++ code after

theorem size : rows.length = 39 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Next
