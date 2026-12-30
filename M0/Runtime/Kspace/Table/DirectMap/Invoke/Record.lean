import M0.Runtime.Kspace.Table.DirectMap.Invoke.Area

/-! The argument is split into one full physical-address word and
five initialized header bytes. No store touches the copied cursor. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u : State} {d : Nat} {limit : PAddr} {l : Depth} {m n : Memory}

def atPA (d off : Nat) := physical (Stack.addr d + BitVec.ofNat 64 off)
def address (m : Memory) (d : Nat) := put (atPA d 216) 8 0 m
def present (m : Memory) (d : Nat) := put (atPA d 208) 1 1 (address m d)
def tagged (m : Memory) (d : Nat) (l : Depth) := put (atPA d 209) 1 l.level (present m d)
def flags (m : Memory) (d : Nat) (l : Depth) := put (atPA d 210) 2 0x304 (tagged m d l)
def record (m : Memory) (d : Nat) (l : Depth) := put (atPA d 212) 1 2 (flags m d l)

structure Fields (m n : Memory) (d : Nat) (l : Depth) : Prop where
  present : Read imageBank n (Stack.addr d + 208) 1 1
  level : Read imageBank n (Stack.addr d + 209) 1 l.level
  flags : Read imageBank n (Stack.addr d + 210) 2 0x304
  kind : Read imageBank n (Stack.addr d + 212) 1 2
  address : Read imageBank n (Stack.addr d + 216) 8 0
  edits : ∃ t, Writes m t (atPA d 216) 8 ∧ Writes t n (atPA d 208) 5
  writes : Writes m n (atPA d 208) 16

theorem fields (room : Cursor.Room d) (space : Walk.StackSpace m) (l : Depth) :
    Fields m (record m d l) d l := by
  have a := full room space
  have b := single room space 208
  have c := single room space 209
  have f := double room space
  have g := single room space 212
  have pa : (atPA d 216).toNat = initStackPA.toNat + (d+216) := a.offset
  have pb : (atPA d 208).toNat = initStackPA.toNat + (d+208) := b.offset
  have pc : (atPA d 209).toNat = initStackPA.toNat + (d+209) := c.offset
  have pf : (atPA d 210).toNat = initStackPA.toNat + (d+210) := f.offset
  have pg : (atPA d 212).toNat = initStackPA.toNat + (d+212) := g.offset
  have wa := Writes.store m (atPA d 216) 8 0
  have wb := Writes.store (address m d) (atPA d 208) 1 1
  have wc := Writes.store (present m d) (atPA d 209) 1 l.level
  have wf := Writes.store (tagged m d l) (atPA d 210) 2 0x304
  have wg := Writes.store (flags m d l) (atPA d 212) 1 2
  have whole : Writes (address m d) (record m d l) (atPA d 208) 5 :=
    (((wb.widen (by omega) (by omega)).trans (wc.widen (by omega) (by omega))).trans
      (wf.widen (by omega) (by omega))).trans (wg.widen (by omega) (by omega))
  have va : Word (address m d) (atPA d 216) 8 0 := same a.space 0
  have vb : Word (present m d) (atPA d 208) 1 1 := same (wa.has b.space) 1
  have vc : Word (tagged m d l) (atPA d 209) 1 l.level := same (wb.has (wa.has c.space)) _
  have vf : Word (flags m d l) (atPA d 210) 2 0x304 := same (wc.has (wb.has (wa.has f.space))) _
  have vg : Word (record m d l) (atPA d 212) 1 2 := same (wf.has (wc.has (wb.has (wa.has g.space)))) _
  have head : Word (record m d l) (atPA d 208) 1 1 :=
    wg.keep (wf.keep (wc.keep vb (.inr (by omega))) (.inr (by omega))) (.inr (by omega))
  have rank : Word (record m d l) (atPA d 209) 1 l.level :=
    wg.keep (wf.keep vc (.inr (by omega))) (.inr (by omega))
  have attr : Word (record m d l) (atPA d 210) 2 0x304 := wg.keep vf (.inr (by omega))
  have tail : Word (record m d l) (atPA d 216) 8 0 := whole.keep va (.inl (by omega))
  exact ⟨⟨b.ok,head⟩,⟨c.ok,rank⟩,⟨f.ok,attr⟩,⟨g.ok,vg⟩,⟨a.ok,tail⟩,
    ⟨_,wa,whole⟩,(wa.widen (by omega) (by omega)).trans (whole.widen (by omega) (by omega))⟩

end M0.Runtime.Kspace.Table.DirectMap.Invoke
