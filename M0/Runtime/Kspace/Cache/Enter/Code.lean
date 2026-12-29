import M0.Runtime.Kspace.Next.Code

/-! Borrow the one-page cache and call the pool allocator to refill
it on a miss. The busy-cache and nonempty-cache paths diverge. -/
namespace M0.Runtime.Kspace.Cache.Enter
open MachCSL M0.Early

def entry := Next.exitPC
def countPC := entry+0x86
def refillPC := entry+0x1a2
def returnPC := refillPC+14
def exitPC := refillPC+6+(-0x1000)+0x6a2

def window : Binary.Snapshot :=
  [⟨entry.toNat,30,0x06c50663460502a6c76300c930234689567d00c455132205186300093503⟩,
   ⟨countPC.toNat,8,0x10058c6306893583⟩,
   ⟨refillPC.toNat,14,0x6a2080e7fffff097698565a16505⟩]

def borrow := rv_sites% window [entry,entry+30]
def count := rv_sites% window [countPC,countPC+8]
def refill := rv_sites% window [refillPC,returnPC]
def sites := borrow ++ count ++ refill
def rows := code sites

theorem size : rows.length = 16 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Kspace.Cache.Enter
