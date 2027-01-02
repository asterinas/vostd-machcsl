import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Chain.Link

/-! Resume at the boundary dictated by the boot configuration. A level-two
guard can cover several populated tables. A completed descriptor iterator
runs its destructor before returning control to the region search. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

def following (b : BootConfig) : Chain.Chunk :=
  if Chain.eligible b then Chain.remaining b
  else ⟨base b + BitVec.ofNat 64 (mappedBytes b),
    descriptorStart b + BitVec.ofNat 64 (mappedBytes b),bytesLeft b⟩

def checkpoint (b : BootConfig) :=
  if (following b).bytes = 0 then Drop.nextPC else KA.cursorMap

def program := completeRows ++ Drop.cleanupRows

theorem included : completeRows ++ Chain.program ⊆ program := by
  apply List.append_subset.mpr
  exact ⟨List.subset_append_left ..,List.append_subset.mpr
    ⟨Chain.coveredRows.trans (List.subset_append_left ..),List.subset_append_right ..⟩⟩

structure Result (img : Image) (b : BootConfig) (s z : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word parent : PAddr) : Prop where
  trace : ∃ v, BatchMapped img b s v r a x word parent ∧
    if Chain.eligible b then Chain.Finished img b z r a word parent
    else if bytesLeft b = 0 then Drop.Cleaned b v z (node b r a parent) (Drop.allow b r a parent)
    else z = v

theorem Result.more (h : Result img b s z r a x word parent) (live : (following b).bytes ≠ 0) :
    Chain.Sent z (following b) := by
  obtain ⟨v,first,out⟩ := h.trace
  by_cases go : Chain.eligible b = true
  · rw [following,ite_eq_left go] at live ⊢
    rw [ite_eq_left go] at out
    exact out.more live
  rw [following,ite_eq_right go] at live ⊢
  change bytesLeft b ≠ 0 at live
  rw [ite_eq_right go,ite_eq_right live] at out
  subst z
  obtain ⟨_,_,installed⟩ := first.trace
  exact installed.again live

theorem Result.rootValue (h : Result img b s z r a x word parent) (_p : Plan b)
    (last : (following b).bytes = 0) : z.regs.get 8 = Slot.va a 0 := by
  obtain ⟨v,first,out⟩ := h.trace
  by_cases go : Chain.eligible b = true
  · rw [following,ite_eq_left go] at last
    rw [ite_eq_left go] at out
    obtain ⟨_,loop,clear⟩ := out.trace
    rw [ite_eq_left last] at clear
    exact clear.clean.root.trans loop.rootValue
  rw [following,ite_eq_right go] at last
  change bytesLeft b = 0 at last
  rw [ite_eq_right go,ite_eq_left last] at out
  obtain ⟨_,mapping,installed⟩ := first.trace
  obtain ⟨_,dest,done⟩ := installed.trace
  exact out.root.trans ((done.savedRoot dest.saved).trans mapping.request.root)

theorem Result.done (h : Result img b s z r a x word parent) (p : Plan b)
    (last : (following b).bytes = 0) :
    z.regs.get 2 = Stack.addr cursorDepth ∧ z.regs.get 3 = KA.cpuLocal ∧
    Word z.mem (Unlock.flag b (node b r a parent)) 1 0 ∧
    ∀ i < 4, PadIntegral.Read imageBank z.mem (DirectMap.Drop.tag cursorDepth i) 8 0 := by
  obtain ⟨v,first,out⟩ := h.trace
  by_cases go : Chain.eligible b = true
  · rw [following,ite_eq_left go] at last
    rw [ite_eq_left go] at out
    obtain ⟨sp,gp,lock,tags,_⟩ := out.done p last
    exact ⟨sp,gp,lock,tags⟩
  rw [following,ite_eq_right go] at last
  change bytesLeft b = 0 at last
  rw [ite_eq_right go,ite_eq_left last] at out
  obtain ⟨_,_,installed⟩ := first.trace
  obtain ⟨sp,gp,rest⟩ := out.facts p
  exact ⟨sp,gp.trans installed.position.2.2.2,rest⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def output (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word parent : PAddr) : IProp GF :=
  if Chain.eligible b then Chain.assets b real r a word parent (Chain.history b r a)
  else mapped b real r a word parent

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem continueBatch (elf : Kspace.Next.ImageOK img) (first : BatchMapped img b s v r a x word parent)
    (small : Cursor.wide b.limit = false) (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (endPC b)
      iprop(v.own cpu ∗ mapped b real r a word parent) Chain.program (checkpoint b)
      iprop(∃ q : PAddr, ∃ z : State, ⌜Result img b s z r a x word q⌝ ∗
        z.own cpu ∗ output b real r a word q) := by
  by_cases go : Chain.eligible b = true
  · have path := Chain.verify (rsw := rsw) (real := real) cpu hc image p cov ram
      elf small region (.ofBool go) first
    simp only [checkpoint,following,output,ite_eq_left go]
    apply path.consequence .rfl
    iintro ⟨%z,%out,H⟩
    iexists parent,z
    iframe H
    ipureintro
    exact ⟨v,first,by rw [ite_eq_left go]; exact out⟩
  simp only [checkpoint,following,output,ite_eq_right go]
  by_cases last : bytesLeft b = 0
  · obtain ⟨_,_,installed⟩ := first.trace
    obtain ⟨z,path,out⟩ := Drop.cleanup (rsw := rsw) (real := real) cpu hc image p cov ram
      small region last installed
    rw [endPC,Loop.targetPCAt,ite_eq_left last,ite_eq_left last]
    refine Replay.Program.embedTransition ?_ (List.subset_append_right ..)
    apply path.consequence .rfl
    iintro H
    iexists parent,z
    iframe H
    ipureintro
    exact ⟨v,first,by rw [ite_eq_right go,ite_eq_left last]; exact out⟩
  rw [endPC,Loop.targetPCAt,ite_eq_right last,ite_eq_right last]
  have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
    cpu cfg KA.cursorMap iprop(v.own cpu ∗ mapped b real r a word parent)
  refine Replay.Program.embedTransition ?_ (List.nil_subset _)
  apply path.consequence .rfl
  iintro H
  iexists parent,v
  iframe H
  ipureintro
  exact ⟨v,first,by rw [ite_eq_right go,ite_eq_right last]⟩

theorem verify (elf : Kspace.Next.ImageOK img) (h : FirstMapping img b s u r a x word)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts)
    (region : Backed b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(u.own cpu ∗ mappedPage b real r a word) program (checkpoint b)
      iprop(∃ parent : PAddr, ∃ z : State, ⌜Result img b s z r a x word parent⌝ ∗
        z.own cpu ∗ output b real r a word parent) := by
  have first := mapBatch (real := real) (rsw := rsw) cpu hc image p cov ram elf h small isa region
  refine Replay.Program.embedTransition (first.append ?_) included
  intro prog ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%q,%v,%batch,Hown⟩,HΦ⟩
  iapply continueBatch (rsw := rsw) (real := real) cpu hc image p cov ram elf batch small region prog ok
  iframe Hw Hc Hclk Hp HT Hown HΦ

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
