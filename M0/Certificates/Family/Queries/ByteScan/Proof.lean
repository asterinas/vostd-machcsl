import M0.Certificates.Family.Queries.ByteScan.Spec

/-! Establish the two linked blocks of each search. The induction over
the remaining bytes is shared by every site and both branch outcomes. -/
namespace M0.Runtime.Reloc.Family.Queries.ByteScan
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Property

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

variable [w : Stack.Window] {h : Mask} {d : Data}

private def branchPC : Loop → PAddr
  | .property => rv_pc% KA.strAtOffset [18]
  | .skip => rv_pc% KA.skipNode [43]
  | .child _ => rv_pc% KA.nodeFind [78]
  | .stem => rv_pc% KA.nodeFind [138]
  | .indexed => rv_pc% KA.cstrNew [5]
  | .tail => rv_pc% KA.fromUtf8 [64]
  | .split _ => rv_pc% KA.splitNext [41]
  | .head _ => rv_pc% KA.memchrAligned [14]
  | .finishAligned _ => rv_pc% KA.memchrAligned [48]

private def tests : Loop → List Site
  | .property => (Blocks.strAtOffset_at17.sites.getD []).drop 1
  | .skip => (Blocks.skipNode_at42.sites.getD []).drop 1
  | .child _ => (Blocks.nodeFind_at77.sites.getD []).drop 1
  | .stem => (Blocks.nodeFind_at137.sites.getD []).drop 1
  | .indexed => (Blocks.cstrNew_at3.sites.getD []).drop 2
  | .tail => (Blocks.fromUtf8_at63.sites.getD []).drop 1
  | .split _ => (Blocks.splitNext_at40.sites.getD []).drop 1
  | .head _ => (Blocks.memchrAligned_at13.sites.getD []).drop 1
  | .finishAligned _ => (Blocks.memchrAligned_at47.sites.getD []).drop 1

def Storage.allows (src : Storage) (h : Mask) (a : PAddr) : Bool :=
  match src with
  | .tree => decide (h.outside a.toNat 1)
  | .image => true

private theorem imageByte (l : Decode) (d : Data) (cs : Cells) (a : PAddr)
    (legalAddr : legal a 1 Stack.localBank = true) (outside : ¬inStack a 1 = true)
    (inside : inRO a 1 = true) :
    fetch d cs l.op (.lit a) = some (.lit (l.word (d.ro (roOffset a)))) := by
  have single (bytes : Bytes) (i : Nat) : l.op.extend (Early.read bytes i l.op.width) =
      l.word (bytes i) := by
    cases l <;> simp [Decode.op,Load.extend,Load.width,Early.read,Decode.word]
  have width : l.op.width = 1 := by cases l <;> rfl
  have permit : legal a l.op.width Stack.localBank = true := by rw [width]; exact legalAddr
  have clear : ¬ inStack a l.op.width = true := by rw [width]; exact outside
  have ro : inRO a l.op.width = true := by rw [width]; exact inside
  rw [fetch,ite_eq_left permit,ite_eq_right clear,ite_eq_left ro,single]

/-- A guarded signed or unsigned byte load from a DTB or a linked
read-only span. No assumption on the caller's registers is needed. -/
theorem Storage.read (src : Storage) (l : Decode) (s : Model) (j : Nat)
    (mask : src.valid h j = true) (room : j < src.limit d) (small : d.size < 2^64) :
    let a := BitVec.ofNat 64 j + (0 : PAddr)
    src.allows h a = true ∧
      fetch d s.cells l.op (src.address a) = some (.lit (l.word (src.text d j))) := by
  dsimp only
  rw [show BitVec.ofNat 64 j + (0 : PAddr) = BitVec.ofNat 64 j from BitVec.add_zero _]
  cases src with
  | tree =>
    change j < d.size at room
    have off : (BitVec.ofNat 64 j).toNat = j := by simp; omega
    have width : l.op.width = 1 := by cases l <;> rfl
    have hit : readable d (BitVec.ofNat 64 j) l.op.width = true := by simp [readable,off,width]; omega
    refine ⟨by rw [Storage.allows,off]; exact mask,?_⟩
    rw [Storage.address,fetch,ite_eq_left (by exact hit)]
    rw [off]
    cases l <;> simp [Decode.op,Load.extend,Load.width,Early.read,Decode.word,Storage.text]
  | image =>
    simp only [Storage.valid,Bool.and_eq_true] at mask
    have outside := Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp mask.1.2)
    exact ⟨rfl,imageByte l d s.cells (BitVec.ofNat 64 j) mask.1.1 outside mask.2⟩

theorem appendSites (h : Mask) (d : Data) (pc : PAddr) (s : Model) (xs ys : List Site) :
    Family.sites h d pc s (xs ++ ys) =
      (Family.sites h d pc s xs).bind fun q => Family.sites h d q.1 q.2 ys := by
  induction xs generalizing pc s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,Family.sites,Family.sites]
    split <;> simp only [Option.bind_assoc,ih,Option.bind_none]

private def readPC (l : Loop) : PAddr :=
  match l with
  | .indexed => rv_pc% KA.cstrNew [4]
  | _ => l.start

private def reads : Loop → List Site
  | .property => Blocks.strAtOffset_at17.sites.getD []
  | .skip => Blocks.skipNode_at42.sites.getD []
  | .child _ => Blocks.nodeFind_at77.sites.getD []
  | .stem => Blocks.nodeFind_at137.sites.getD []
  | .indexed => (Blocks.cstrNew_at3.sites.getD []).drop 1
  | .tail => Blocks.fromUtf8_at63.sites.getD []
  | .split _ => Blocks.splitNext_at40.sites.getD []
  | .head _ => Blocks.memchrAligned_at13.sites.getD []
  | .finishAligned _ => Blocks.memchrAligned_at47.sites.getD []

private def located (l : Loop) (src : Storage) (j : Nat) (last : Value) :=
  match l with
  | .indexed => src.address (BitVec.ofNat 64 j)
  | _ => last

/-- In the indexed loop the first instruction forms the address
from the constant base and the positive index. -/
private theorem locate (l : Loop) (src : Storage) (h : Mask) (d : Data)
    (s : Model) (j used total : Nat) (last : Value) :
    Family.step h d l.start (l.frame src s j used total last) =
      Family.sites h d (readPC l) (l.frame src s j used total (located l src j last)) (reads l) := by
  cases l
  case tail => kernel_rfl
  case split => kernel_rfl
  case head => kernel_rfl
  case finishAligned => kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  let u := Loop.indexed.frame src s j used total last
  let addr := BitVec.ofNat 64 j - BitVec.ofNat 64 used + BitVec.ofNat 64 used
  let es := [Effect.core 13 (src.address addr)]
  let xs := Blocks.cstrNew_at3.sites.getD []
  have code (t : Model) : Family.step h d Loop.indexed.start t =
      Family.sites h d Loop.indexed.start t xs := by dsimp +zetaDelta only; kernel_rfl
  have add : Family.sites h d Loop.indexed.start u (xs.take 1) =
      some (readPC .indexed,output u es) := by
    apply observed (es := es)
    · cases src <;> dsimp +zetaDelta only <;> kernel_rfl
    · rfl
  have out : output u es = Loop.indexed.frame src s j used total (src.address (BitVec.ofNat 64 j)) := by
    simp only [output,es,addr,BitVec.sub_add_cancel,List.foldl_cons,List.foldl_nil,
      Effect.out,u,Loop.frame,Loop.dst]
    congr 1
    funext i
    by_cases test : i = 13#5 <;> simp [Regs.set,test]
  rw [code,← List.take_append_drop 1 xs,appendSites,add,Option.bind_some,out]
  rfl

private theorem load (l : Loop) (src : Storage) (s : Model) (j used total : Nat) (last : Value)
    (mask : src.valid h j = true) (room : j < src.limit d) (small : d.size < 2^64) :
    Family.step h d l.start (l.frame src s j used total last) =
      some (if l.test (src.text d j) = true then l.hit else l.next,
        l.frame src s j used total (.lit (l.decode.word (src.text d j)))) := by
  let a := BitVec.ofNat 64 j + (0 : PAddr)
  obtain ⟨allow,fetchByte⟩ := src.read (d := d) l.decode s j mask room small
  rw [locate]
  let r := l.frame src s j used total (located l src j last)
  have eq : Family.sites h d (readPC l) r (reads l) =
      if readPC l = readPC l ∧ src.allows h a = true then
        ((fetch d s.cells l.decode.op (src.address a)).bind fun x =>
          some (branchPC l,Model.mk (r.regs.set l.dst x) s.cells)).bind fun q =>
            Family.sites h d q.1 q.2 (tests l)
      else none := by
    cases src <;> cases l <;> dsimp +zetaDelta only <;> kernel_rfl
  rw [eq,ite_eq_left ⟨rfl,allow⟩,fetchByte,Option.bind_some,Option.bind_some]
  have branch : Family.sites h d (branchPC l)
      ⟨r.regs.set l.dst (.lit (l.decode.word (src.text d j))),s.cells⟩ (tests l) =
      some (if l.test (src.text d j) then l.hit else l.next,
        Model.mk (r.regs.set l.dst (.lit (l.decode.word (src.text d j)))) s.cells) := by
    cases src <;> cases l <;> dsimp +zetaDelta only <;> kernel_rfl
  rw [branch]
  congr 3
  funext x
  by_cases hit : x = l.dst <;> simp [r,Loop.frame,Regs.set,hit]

private def increments : Loop → List Site
  | .property => Blocks.strAtOffset_at19.sites.getD []
  | .skip => Blocks.skipNode_at44.sites.getD []
  | .child _ => Blocks.nodeFind_at79.sites.getD []
  | .stem => Blocks.nodeFind_at139.sites.getD []
  | .indexed => Blocks.cstrNew_at6.sites.getD []
  | .tail => Blocks.fromUtf8_at65.sites.getD []
  | .split _ => Blocks.splitNext_at42.sites.getD []
  | .head _ => Blocks.memchrAligned_at15.sites.getD []
  | .finishAligned _ => Blocks.memchrAligned_at49.sites.getD []

private def jumps : Loop → PAddr
  | .property => rv_pc% KA.strAtOffset [21]
  | .skip => rv_pc% KA.skipNode [46]
  | .child _ => rv_pc% KA.nodeFind [83]
  | .stem => rv_pc% KA.nodeFind [141]
  | .indexed => rv_pc% KA.cstrNew [7]
  | .tail => rv_pc% KA.fromUtf8 [67]
  | .split _ => rv_pc% KA.splitNext [44]
  | .head _ => rv_pc% KA.memchrAligned [17]
  | .finishAligned _ => rv_pc% KA.memchrAligned [51]

private def prefixLength : Loop → Nat
  | .child _ => 4
  | .indexed => 1
  | _ => 2

private def effects (l : Loop) (src : Storage) (j used total : Nat) : List Effect :=
  let inc := Effect.core l.counter (.lit (Node.Name.count used + (-1)))
  let advance := Effect.core l.cursor (src.address (BitVec.ofNat 64 j + 1))
  match l with
  | .child pad =>
    let t := pad + BitVec.ofNat 64 total + 4 + Node.Name.count used
    [.core 15 (.lit t),inc,.core 15 (.lit (t+(-5))),advance]
  | .indexed => [.core 11 (.lit (BitVec.ofNat 64 used + 1))]
  | _ => [inc,advance]

private def more (l : Loop) (used total : Nat) :=
  match l with
  | .child pad => pad + BitVec.ofNat 64 total + 4 + Node.Name.count used + (-5) != pad
  | .indexed => BitVec.ofNat 64 total != BitVec.ofNat 64 (used+1)
  | _ => Node.Name.count total != Node.Name.count (used+1)

omit w in
private theorem more_iff (l : Loop) {total used : Nat} (room : used+1 ≤ total) (small : total < 2^64) :
    more l used total = true ↔ used+1 < total := by
  have decr : Node.Name.count used + (-1) = Node.Name.count (used+1) := by
    simp only [Node.Name.count,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg]
    rfl
  have eq : Node.Name.count total ≠ Node.Name.count (used+1) ↔ used+1 < total := by
    constructor
    · intro ne
      have : total ≠ used+1 := fun h => ne (congrArg Node.Name.count h)
      omega
    · intro lt e
      have := congrArg (fun x : PAddr => (-x).toNat) e
      simp [Node.Name.count] at this
      omega
  cases l <;> simp only [more,bne_iff_ne,eq]
  case indexed => simpa only [Node.Name.count,Ne,BitVec.neg_inj] using eq
  rename_i pad
  rw [← eq]
  have e : pad + BitVec.ofNat 64 total + 4 + Node.Name.count used + (-5) =
      pad + (BitVec.ofNat 64 total - BitVec.ofNat 64 (used+1)) := by
    let a := BitVec.ofNat 64 total
    rw [BitVec.add_assoc (pad+a) 4,BitVec.add_comm 4 (Node.Name.count used),
      ← BitVec.add_assoc (pad+a),BitVec.add_assoc _ 4 (-5),show (4:PAddr)+(-5)=(-1) by decide,
      BitVec.add_assoc _ _ (-1),decr,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  rw [e]
  simp [Node.Name.count,BitVec.neg_inj,BitVec.add_right_eq_self,BitVec.sub_eq_iff_eq_add]

private theorem branch (l : Loop) (src : Storage) (s : Model) (h : Mask) (d : Data) (j used total : Nat) (last : Value) :
      let v := l.frame src s (j+1) (used+1) total (l.scratch total used last)
      Family.sites h d (jumps l) v ((increments l).drop (prefixLength l)) =
      some (if more l used total then l.start else l.miss,v) := by
    cases l <;> dsimp only <;> kernel_rfl

private theorem atNext (l : Loop) (h : Mask) (d : Data) (v : Model) :
    Family.step h d l.next v = Family.sites h d l.next v (increments l) := by
  cases l <;> kernel_rfl

private theorem adds (l : Loop) (src : Storage) (s : Model) (h : Mask) (d : Data)
    (j used total : Nat) (last : Value) :
    Family.sites h d l.next (l.frame src s j used total last) ((increments l).take (prefixLength l)) =
      some (jumps l,output (l.frame src s j used total last) (effects l src j used total)) := by
  apply observed (es := effects l src j used total)
  · cases src <;> cases l <;> kernel_rfl
  · cases l <;> rfl

omit w in
private theorem overwrite (r : Regs) (a b c : Reg) (x y z u v : Value) (ca : c ≠ a) (cb : c ≠ b) :
    ((((r.set a x).set b y).set c z).set a u).set b v =
      ((r.set a u).set b v).set c z := by
  funext i
  by_cases hit : i = c
  · subst i; simp [Regs.set,ca,cb]
  by_cases ib : i = b
  · simp only [Regs.set,ite_eq_right hit,ite_eq_left ib]
  by_cases ia : i = a
  · simp only [Regs.set,ite_eq_right hit,ite_eq_right ib,ite_eq_left ia]
  simp only [Regs.set,ite_eq_right hit,ite_eq_right ib,ite_eq_right ia]

omit w in
private theorem overwriteChild (r : Regs) (a b c : Reg) (x y z t u p v : Value) (cb : c ≠ b) :
    ((((((r.set a x).set b y).set c z).set c t).set a u).set c p).set b v =
      ((r.set a u).set b v).set c p := by
  funext i
  by_cases hit : i = c
  · subst i; simp [Regs.set,cb]
  by_cases ib : i = b
  · simp only [Regs.set,ite_eq_right hit,ite_eq_left ib]
  by_cases ia : i = a
  · simp only [Regs.set,ite_eq_right hit,ite_eq_right ib,ite_eq_left ia]
  simp only [Regs.set,ite_eq_right hit,ite_eq_right ib,ite_eq_right ia]

omit w in
private theorem overwriteIndex (r : Regs) (a b c : Reg) (x y z u : Value) (ab : a ≠ b) (ac : a ≠ c) :
    (((r.set a x).set b y).set c z).set a u = ((r.set a u).set b y).set c z := by
  funext i
  by_cases hit : i = a
  · subst i; simp [Regs.set,ab,ac]
  simp only [Regs.set,ite_eq_right hit]

private theorem changed (l : Loop) (src : Storage) (s : Model) (j used total : Nat) (last : Value) :
    output (l.frame src s j used total last) (effects l src j used total) =
      l.frame src s (j+1) (used+1) total (l.scratch total used last) := by
  have decr : Node.Name.count used + (-1) = Node.Name.count (used+1) := by
    simp only [Node.Name.count,BitVec.ofNat_add,BitVec.neg_add,BitVec.sub_eq_add_neg]
    rfl
  have adv : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j+1) := by rw [BitVec.ofNat_add]; rfl
  have positive : BitVec.ofNat 64 used + 1 = BitVec.ofNat 64 (used+1) := by rw [BitVec.ofNat_add]; rfl
  have back : BitVec.ofNat 64 (j+1) - BitVec.ofNat 64 (used+1) =
      BitVec.ofNat 64 j - BitVec.ofNat 64 used := by
    rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.sub_eq_iff_eq_add,← BitVec.add_assoc,BitVec.sub_add_cancel]
  cases l <;> simp only [effects,output,List.foldl_cons,List.foldl_nil,Effect.out,
    Loop.scratch,Loop.frame,Loop.counter,Loop.cursor,Loop.dst,Loop.index,Loop.base,decr,adv,positive,back]
  all_goals first | rw [overwriteChild] | rw [overwrite] | rw [overwriteIndex]
  all_goals decide

private theorem tick (l : Loop) (src : Storage) (s : Model) (h : Mask) (d : Data)
    (j used total : Nat) (last : Value) (room : used+1 ≤ total) (small : total < 2^64) :
    Family.step h d l.next (l.frame src s j used total last) =
      some (if used+1 < total then l.start else l.miss,
        l.frame src s (j+1) (used+1) total (l.scratch total used last)) := by
  rw [atNext,← List.take_append_drop (prefixLength l) (increments l),appendSites,
    adds,Option.bind_some,changed]
  have result := branch l src s h d j used total last
  dsimp only at result
  rw [result]
  simp only [more_iff l room small]

/-- Only the bytes through the first match, or the entire slice on a
miss, need to lie outside the mutable fields. Any prior iteration can
be the caller's entry point. -/
theorem run (l : Loop) (src : Storage) (s : Model) (last : Value) {j left used total : Nat}
    (limit : used + left = total) (positive : 0 < left)
    (width : total < 2^64) (small : d.size < 2^64) (within : j + left ≤ src.limit d)
    (mask : ∀ k, j ≤ k → k < j + (search (src.text d) l.test j left).bytes left → src.valid h k = true) :
    let ans := search (src.text d) l.test j left
    Family.run h d l.start (l.frame src s j used total last) (ans.blocks left) =
      some (l.finish src s j used total left ans) := by
  induction left generalizing j used last with
  | zero => omega
  | succ n ih =>
    dsimp only
    have get := @load w h d l src s j used total last
    have read : 0 < (search (src.text d) l.test j (n+1)).bytes (n+1) := by
      cases search (src.text d) l.test j (n+1) <;> simp [Result.bytes]
    have one := get (mask j (by omega) (by omega)) (by omega) small
    rw [search] at mask ⊢
    dsimp only at mask ⊢
    by_cases eq : l.test (src.text d j) = true
    · rw [ite_eq_left eq] at one ⊢
      simp only [Result.blocks,Loop.finish,Nat.mul_zero,Nat.zero_add,Nat.add_zero,
        Family.run,one,Option.bind_some]
    rw [ite_eq_right eq] at one mask ⊢
    let byte := Value.lit (l.decode.word (src.text d j))
    have inc := tick l src s h d j used total byte (by omega) width
    by_cases zero : n = 0
    · subst n
      rw [ite_eq_right (by omega)] at inc
      simp only [ite_true,Result.blocks,Loop.finish,show total-1 = used by omega]
      change Family.run h d _ _ 2 = _
      rw [Family.run,one,Option.bind_some,Family.run,inc,Option.bind_some]
      rfl
    rw [ite_eq_right zero] at mask ⊢
    rw [ite_eq_left (by omega)] at inc
    let rest := search (src.text d) l.test (j+1) n
    have bytes : rest.bump.bytes (n+1) = rest.bytes n + 1 := by
      cases rest <;> rfl
    have blocks : rest.bump.blocks (n+1) = rest.blocks n + 1 + 1 := by
      cases rest <;> simp only [Result.bump,Result.blocks] <;> omega
    have out : l.finish src s j used total (n+1) rest.bump =
        l.finish src s (j+1) (used+1) total n rest := by
      cases rest <;> simp only [Result.bump,Loop.finish] <;>
        simp [Nat.add_left_comm,Nat.add_comm]
    rw [bytes] at mask
    dsimp only [rest] at mask
    rw [blocks,out,Family.run,one,Option.bind_some,Family.run,inc,Option.bind_some]
    exact ih _ (by omega) (by omega) (by omega) (fun k a b => mask k (by omega) (by omega))

omit w in
theorem search_cstr {dt : File} {j left : Nat} {key : Fdt.Name}
    (name : Fdt.cstr dt j left = some key) :
    search (Dtb.byte dt) Loop.property.test j left = .hit key.length 0 := by
  induction left generalizing j key with
  | zero => contradiction
  | succ n ih =>
    rw [Fdt.cstr] at name
    rw [search]
    dsimp only at name ⊢
    have byte : (Dtb.byte dt j).toNat = dt.byte j := by
      rw [Dtb.byte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      unfold Binary.File.byte
      split
      · exact Nat.mod_lt _ (by decide)
      decide
    split at name
    · rename_i eq
      cases name
      have z : Dtb.byte dt j = 0 := BitVec.eq_of_toNat_eq (byte.trans (beq_iff_eq.mp eq))
      rw [z,ite_eq_left (by decide)]
      rfl
    rename_i ne
    obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp name
    have nz : Dtb.byte dt j ≠ 0 := by
      intro eq
      rw [eq] at byte
      exact ne (beq_iff_eq.mpr byte.symm)
    have room : n ≠ 0 := by
      intro eq
      subst n
      contradiction
    have neq : ¬ Loop.property.test (Dtb.byte dt j) = true := by
      intro hit
      change ((Dtb.byte dt j).setWidth 64 == (0 : PAddr)) = true at hit
      have := congrArg BitVec.toNat (beq_iff_eq.mp hit)
      simp at this
      exact nz (BitVec.eq_of_toNat_eq (by change (Dtb.byte dt j).toNat = 0; omega))
    rw [ite_eq_right neq,ite_eq_right room,ih rest]
    rfl

end M0.Runtime.Reloc.Family.Queries.ByteScan
