import M0.Runtime.Kspace.Table.Boot.Install.Finish

/-! The hart-local pointer survives insertion, the two returns and
the same-level cursor advance for every vacant slot and leaf address. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {exec : Bool}
variable {b : BootConfig} {src s t z : State} {a pa word : PAddr}
    {i : Nat} {n : BitVec 16}

theorem Insert.Post.gp {l : DirectMap.Page} (post : Insert.Post b s t a l pa word i n exec) :
    t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,⟨_,⟨_,⟨_,setup,count⟩,item⟩,entry⟩,address⟩ := post
  rw [address.keeps 3 (by decide),entry.keep 3 (by decide),item.keeps 3 (by decide),
    count.keeps 3 (by decide),setup.keeps 3 (by decide)]

theorem Post.gp (post : Post b s t a pa word i n) : t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,prior,insert⟩ := post.splitCall
  exact insert.gp.trans (prior.keeps 3 (by decide))

theorem Finished.gp (fin : Finished b src s t z a pa i) (post : Post b s t a pa word i n) :
    z.regs.get 3 = s.regs.get 3 := by
  obtain ⟨j,_,⟨_,v,_,inner,_,outer⟩,tail,moved⟩ := fin
  have back : v.regs.get 3 = t.regs.get 3 := inner.regs 3
  have out : j.regs.get 3 = v.regs.get 3 := outer.regs 3
  rw [moved.keeps 3 (by decide),tail.keeps 3 (by decide) (by decide),out,back,post.gp]

end M0.Runtime.Kspace.Table.Boot.Install
