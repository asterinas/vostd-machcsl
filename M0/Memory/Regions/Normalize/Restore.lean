import M0.Code.Advance
import M0.Memory.Regions.Normalize.Path
import M0.Runtime.Init.Publish

/-! Both epilogues load their links and the caller's callee-save registers
from the frames created by the corresponding prologues. -/
namespace M0.Regions.Normalize.Restore
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def sites : List Site :=
  rv_sites% KA.snapshot [(rv_pc% KA.normalizeRegions [305]), (rv_pc% KA.normalizeRegions [319]),
    (rv_pc% KA.parse_memory_regions [370]), (rv_pc% KA.parse_memory_regions [388])]
def rows := code sites

theorem count : rows.length = 32 := by decide +kernel

def top := phys source + 0x3000
def upper (old : RegMap) (lo hi : Bytes) :=
  slice (cat 0xc000 lo (saved old hi)) 0xce08

def mem (save up : Bytes) : Memory :=
  [⟨phys bound, 0x60, save⟩, ⟨top, 0x78, up⟩]

def links : List (Reg × Addr) :=
  [(1, Publish.start), (8, Copy.infoDst), (9, Publish.flag), (18, KA.sp - 0x180)]

theorem links_eq (old : RegMap) (ho : ready old) :
    Reserved.update old links = old := by
  obtain ⟨a,_,b,c,_,_,d,_⟩ := ho
  have h : old.get 1 = Publish.start := a
  have j : old.get 8 = Copy.infoDst := b
  have k : old.get 9 = Publish.flag := c
  unfold links
  simp only [Reserved.update, set_known old _ _ h, set_known old _ _ j, set_known old _ _ k,
    set_known old _ _ d]

def state (r old : RegMap) (save lo hi : Bytes) : State :=
  ⟨r, mem save (upper old lo hi)⟩

def restored (s : State) := (finish afterMerge s sites).regs

def check (s : State) : Option Memory :=
  if checkWord (s.regs.get 2) Publish.stack && checkWord (s.regs.get 8) Copy.infoDst &&
      checkWord (s.regs.get 9) Publish.flag && checkWord (s.regs.get 18) (KA.sp - 0x180)
  then some s.mem else none

theorem checked (s : State) (h : observe afterMerge s sites Publish.start check = some s.mem) :
    Early.run afterMerge s sites = some (Publish.start, ⟨restored s, s.mem⟩) ∧
      Publish.ready (restored s) := by
  unfold observe at h
  unfold restored finish
  cases he : Early.run afterMerge s sites with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨pc, r, m⟩ := p
    simp only [he, check, checkWord_eq] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    split at h
    case isFalse => contradiction
    rename_i hr
    obtain rfl := Option.some.inj h
    subst pc
    refine ⟨rfl, ?_⟩
    simp only [Bool.and_eq_true, checkWord_eq, and_assoc] at hr
    exact hr

theorem execute (r old : RegMap) (save lo hi : Bytes) (hr : r.get 2 = sp) (ho : ready old)
    (hs : read save 0x40 8 = (rv_next% entry [370])) :
    let s := state r old save lo hi
    Early.run afterMerge s sites = some (Publish.start, ⟨restored s, s.mem⟩) ∧
      Publish.ready (restored s) := by
  have h :
      let s := state (r.set 2 sp) (Reserved.update old links)
        (write save 0x40 8 (rv_next% entry [370])) lo hi
      observe afterMerge s sites Publish.start check = some s.mem := by
    dsimp only
    kernel_rfl
  rw [set_known r _ _ hr, links_eq old ho, Dram.unchanged _ hs] at h
  exact checked _ h

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def ownsFrames (save up : Bytes) : IProp GF :=
  iprop(block (phys bound) 0x60 save ∗ block top 0x78 up)

theorem restore (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r old : RegMap) (save lo hi : Bytes) (hr : r.get 2 = sp) (ho : ready old)
    (hs : read save 0x40 8 = (rv_next% entry [370])) :
    let s := state r old save lo hi
    let fr := ownsFrames (GF := GF) save (upper old lo hi)
    path cpu c afterMerge iprop(gprFile cpu r ∗ fr) rows Publish.start
      iprop(gprFile cpu (restored s) ∗ fr) := by
  dsimp only
  have h := (execute r old save lo hi hr ho hs).1
  refine (Early.run_path cpu c hc _ _ _ _ _ h).consequence ?_ ?_
  · simp only [state, State.own, mem, owns, Span.own, ownsFrames]
    iintro ⟨Hr,Hs,Hu⟩; iframe Hr Hs Hu
  · simp only [state, State.own, mem, owns, Span.own, ownsFrames]
    iintro ⟨Hr,Hs,Hu,_⟩; iframe Hr Hs Hu

end M0.Regions.Normalize.Restore
