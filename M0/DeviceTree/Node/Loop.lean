import M0.DeviceTree.Node.Group

/-! Loop invariant for find_node's property group. The two slice words
are mutable. All other caller state needed for recursive descent is
unchanged on every iteration. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

structure Query where
  out : PAddr
  key : PAddr
  count : PAddr
  parent : PAddr
  extent : PAddr

structure Live (r : RegMap) (q : Query) : Prop where
  sp : r.get 2 = KA.sp - 0x3340
  slice : r.get 9 = KA.sp - 0x31b0
  tree : r.get 18 = KA.deviceTree
  prop : r.get 20 = 0x3000000
  three : r.get 21 = 3
  out : r.get 8 = q.out
  key : r.get 22 = q.key
  count : r.get 24 = q.count
  parent : r.get 19 = q.parent
  extent : r.get 26 = q.extent

variable {m : Memory} {dt : File} {pa : PAddr} {j k : Nat} {key : Fdt.Name}
  {r : RegMap} {st : Bytes} {q : Query}

theorem Live.dispatch (live : Live r q) (v : PAddr) (tok : Nat) : Live (dispatched r v tok) q :=
  ⟨live.sp, live.slice, live.tree, live.prop, live.three, live.out, live.key, live.count,
    live.parent, live.extent⟩

theorem Live.resume (live : Live r q) {u : RegMap} (p : Returned (arguments r) u) (v : PAddr) :
    Live (u.set 10 v) q :=
  ⟨p.sp.trans live.sp, p.s1.trans live.slice, p.s2.trans live.tree,
    (p.saved 20 (by decide) (by decide)).trans live.prop,
    (p.saved 21 (by decide) (by decide)).trans live.three, p.s0.trans live.out,
    (p.saved 22 (by decide) (by decide)).trans live.key,
    (p.saved 24 (by decide) (by decide)).trans live.count,
    (p.saved 19 (by decide) (by decide)).trans live.parent,
    (p.saved 26 (by decide) (by decide)).trans live.extent⟩

theorem repeatCheck (c : Context) (reader : Reader c.bank m pa dt)
    (s : Slice st 0xe50 pa dt j) (cursor : r.get 9 = KA.sp - 0x31b0)
    (limit : r.get 21 = 3) (room : j + 4 ≤ Fdt.word dt 36) :
    program.run c.bank (rv_pc% KA.nodeFind [327]) (frame r st m) 1 =
      some (propLoop, frame (r.set 10 (available dt j)) st m) := by
  have cond : bcond .BLTU ((r.set 10 (available dt j)).get 21)
      ((r.set 10 (available dt j)).get 10) = true := by
    change bcond .BLTU (r.get 21) (available dt j) = true
    rw [limit]
    simp only [bcond, BitVec.ult, decide_eq_true_eq, available_eq reader]
    change 3 < Fdt.word dt 36 - j
    omega
  rw [one Blocks.nodeFind_at327]
  simp only [sites, Blocks.nodeFind_at327, basic, Option.getD_some]
  erw [loadSlot c.window 9 10 0xe50 8 (rv_pc% KA.nodeFind [328]) (available dt j) cursor (by decide)
        (by decide +kernel) s.len,
      branch .BLTU 21 10 (-0x32) true propLoop cond]
  rfl

theorem oneField (c : Context) (reader : Reader c.bank m pa dt)
    (live : Live r q) (s : Slice st 0xe50 pa dt j) (item : Item dt j key)
    (text : Ascii.Text c.bank m (keyVA pa dt (keyOff dt j)) key.length)
    (room : afterItem dt j + 4 ≤ Fdt.word dt 36) :
    ∃ blocks t st', program.run c.bank propLoop (frame r st m) blocks =
        some (propLoop, frame t st' m) ∧ Live t q ∧
      Slice st' 0xe50 pa dt (afterItem dt j) ∧ Parsed st' 0xd60 pa dt j key ∧
      Kept st st' 0xc80 0xd60 0xe50 := by
  have l : j+4 ≤ Fdt.word dt 36 := by unfold afterItem at room; omega
  have a := classify c live.slice live.prop s.ptr (reader.tag l item.tag (by decide) st)
    (.inr (.inr rfl))
  let z := dispatched r (address pa dt j) 3
  have pass : Live z q := live.dispatch _ _
  have b := call c (r := z) st m pass.sp pass.slice
  have args : Call (arguments z) 0xc80 0xd60 0xe50 :=
    ⟨pass.sp,rfl,rfl,pass.tree,by change (rv_pc% KA.nodeFind [327]).toNat % 2 = 0; decide +kernel⟩
  obtain ⟨_,u,st',d,p,h,v,k⟩ := run c.window reader findLayout args s item text
  have e := repeatCheck c reader h (p.s1.trans pass.slice)
    ((p.saved 21 (by decide) (by decide)).trans pass.three) room
  exact ⟨_,_,_,Program.chain (Program.chain a b) (Program.chain d e),pass.resume p _,h,v,k⟩

def Texts (bank : RamBank) (m : Memory) (pa : PAddr) (dt : File) (j : Nat) : Prop :=
  ∀ pos key, Reaches dt j pos → Item dt pos key →
    Ascii.Text bank m (keyVA pa dt (keyOff dt pos)) key.length

theorem loop (c : Context) (reader : Reader c.bank m pa dt)
    (live : Live r q) (s : Slice st 0xe50 pa dt j) (g : Group dt j k)
    (text : Texts c.bank m pa dt j) :
    ∃ blocks t st', program.run c.bank propLoop (frame r st m) blocks =
        some (propLoop, frame t st' m) ∧ Live t q ∧
      Slice st' 0xe50 pa dt k ∧ Kept st st' 0xc80 0xd60 0xe50 := by
  induction g generalizing r st with
  | stop => exact ⟨0,r,st,rfl,live,s,fun _ _ _ _ => rfl⟩
  | step item tail ih =>
    obtain ⟨_,_,_,a,p,h,_,kept⟩ := oneField c reader live s item
      (text _ _ (.here _) item) tail.room
    obtain ⟨_,_,_,b,u,l,k⟩ := ih p h fun pos key toPos v => text pos key (.step item toPos) v
    exact ⟨_,_,_,Program.chain a b,u,l,fun j f o d => (k j f o d).trans (kept j f o d)⟩

end M0.Runtime.Node.Property
