import M0.Runtime.Allocation.LogCall

/-! Publish the three payload bytes before the release store and reload
all three saved registers. The footprint of the callee is exactly its
three stack slots and the four bytes of the command-line Once object. -/
namespace M0.Runtime.Allocation.Log
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime.Blocks M0.Runtime.Report M0.Rust.PostFdt
open M0.Logger.Command

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def payload (m : Memory) := put (pa+3) 1 8 (put (pa+2) 1 0 (put (pa+1) 1 1 m))
def completed (r : RegMap) (m : Memory) := put pa 1 2 (payload (locked r m))

theorem cacheWrites (r : RegMap) (m : Memory) : Writes (frame r m) (completed r m) pa 4 := by
  refine (Writes.store (frame r m) pa 4 1).trans
    (((Writes.store _ (pa+1) 1 1).widen ?_ ?_).trans
      (((Writes.store _ (pa+2) 1 0).widen ?_ ?_).trans
        (((Writes.store _ (pa+3) 1 8).widen ?_ ?_).trans
          ((Writes.store _ pa 1 2).widen ?_ ?_))))
  all_goals decide +kernel

variable {b : BootConfig} {m : Memory} {r : RegMap} {allowHigh : Bool}

theorem restoredSlots (mem : Space b m) (r : RegMap) : Slots r (completed r m) := by
  have w := cacheWrites r m
  have h := slots mem r
  exact ⟨w.keep h.ra (by decide +kernel),w.keep h.s0 (by decide +kernel),
    w.keep h.s1 (by decide +kernel)⟩

theorem cachedLevel (space : Space b m) (r : RegMap) : Word (completed r m) (pa+3) 1 8 := by
  have h : Has m (pa+3) 1 := space.bssWord
  have h' := (stackWrites r m).has h
  exact other (same (((h'.put _ _ _).put _ _ _).put _ _ _) _) (by decide +kernel) _

def values (r : RegMap) (a n : PAddr) := publishing (command r a n)

theorem publishCache (p : Plan b allowHigh) (space : Space b m) (r : RegMap) (a n : PAddr) :
    program.step b.ram Logger.afterCall ⟨command r a n,m⟩ =
      suffixRun cmdSlow_at29 9 b.ram ((rv_pc% KA.cmdSlow [38]),⟨values r a n,put pa 1 2 (payload m)⟩) := by
  have h0 : Has m (pa+1) 1 := space.bssWord
  have e0 : program.step b.ram Logger.afterCall ⟨command r a n,m⟩ =
      (Act.run (rv_pc% KA.cmdSlow [33]) (rv_pc% KA.cmdSlow [34]) ⟨values r a n,m⟩
        (.store .sb 8 11 1) b.ram).bind (suffixRun cmdSlow_at29 5 b.ram) := by kernel_rfl
  have h1 : Has m (pa+2) 1 := space.bssWord
  have e1 (u : Memory) : suffixRun cmdSlow_at29 5 b.ram ((rv_pc% KA.cmdSlow [34]),⟨values r a n,u⟩) =
      (Act.run (rv_pc% KA.cmdSlow [34]) (rv_pc% KA.cmdSlow [35]) ⟨values r a n,u⟩
        (.store .sb 8 12 2) b.ram).bind (suffixRun cmdSlow_at29 6 b.ram) := by kernel_rfl
  have h2 : Has m (pa+3) 1 := space.bssWord
  have e2 (u : Memory) : suffixRun cmdSlow_at29 6 b.ram ((rv_pc% KA.cmdSlow [35]),⟨values r a n,u⟩) =
      (Act.run (rv_pc% KA.cmdSlow [35]) (rv_pc% KA.cmdSlow [36]) ⟨values r a n,u⟩
        (.store .sb 8 13 3) b.ram).bind (suffixRun cmdSlow_at29 7 b.ram) := by kernel_rfl
  have h3 : Has m (pa) 1 := space.bssWord
  have e3 (u : Memory) : suffixRun cmdSlow_at29 7 b.ram ((rv_pc% KA.cmdSlow [36]),⟨values r a n,u⟩) =
      (Act.run (rv_pc% KA.cmdSlow [37]) (rv_pc% KA.cmdSlow [38]) ⟨values r a n,u⟩
        (.store .sb 8 9 0) b.ram).bind (suffixRun cmdSlow_at29 9 b.ram) := by kernel_rfl
  rw [e0,store (op := .sb) (r := values r a n) (rs := 8) (rt := 11) (k := 1)
    (va := KA.cmdOnce+1) (a := pa+1) rfl rfl (p.legal (KA.cmdOnce+1) 1) h0,Option.bind_some]
  rw [e1,store (op := .sb) (r := values r a n) (rs := 8) (rt := 12) (k := 2)
    (va := KA.cmdOnce+2) (a := pa+2) rfl rfl (p.legal (KA.cmdOnce+2) 1) (h1.put _ _ _),Option.bind_some]
  rw [e2,store (op := .sb) (r := values r a n) (rs := 8) (rt := 13) (k := 3)
    (va := KA.cmdOnce+3) (a := pa+3) rfl rfl (p.legal (KA.cmdOnce+3) 1) ((h2.put _ _ _).put _ _ _),Option.bind_some]
  rw [e3,store (op := .sb) (r := values r a n) (rs := 8) (rt := 9) (k := 0)
    (va := KA.cmdOnce) (a := pa) rfl rfl (p.legal (KA.cmdOnce) 1) (((h3.put _ _ _).put _ _ _).put _ _ _),Option.bind_some]
  have h : put pa 1 (Store.sb.value ((values r a n).get 9))
      (put (pa+3) 1 (Store.sb.value ((values r a n).get 13))
        (put (pa+2) 1 (Store.sb.value ((values r a n).get 12))
          (put (pa+1) 1 (Store.sb.value ((values r a n).get 11)) m))) =
      put pa 1 2 (payload m) := by kernel_rfl
  exact congrArg (fun u => suffixRun cmdSlow_at29 9 b.ram ((rv_pc% KA.cmdSlow [38]),⟨values r a n,u⟩)) h

def returned (r : RegMap) (a n : PAddr) := restored (command r a n) (r.get 8) (r.get 9)

theorem restore (p : Plan b allowHigh) (h : Slots r m) (a n : PAddr) :
    suffixRun cmdSlow_at29 9 b.ram ((rv_pc% KA.cmdSlow [38]),⟨values r a n,m⟩) =
      some (slowRet,⟨returned r a n,m⟩) := by
  have e0 (q : RegMap) : suffixRun cmdSlow_at29 9 b.ram ((rv_pc% KA.cmdSlow [38]),⟨q,m⟩) =
      (Act.run (rv_pc% KA.cmdSlow [38]) (rv_pc% KA.cmdSlow [39]) ⟨q,m⟩
        (.load .ld 1 2 24) b.ram).bind (suffixRun cmdSlow_at29 10 b.ram) := by kernel_rfl
  rw [e0,load (op := .ld) (r := values r a n) (d := 1) (rs := 2) (k := 24)
    (va := sp+24) (a := stackPA+24) rfl rfl (p.legal (sp+24) 8) h.ra (by decide),Option.bind_some]
  change suffixRun cmdSlow_at29 10 b.ram ((rv_pc% KA.cmdSlow [39]),⟨(values r a n).set 1 slowRet,m⟩) = _
  have e1 (q : RegMap) : suffixRun cmdSlow_at29 10 b.ram ((rv_pc% KA.cmdSlow [39]),⟨q,m⟩) =
      (Act.run (rv_pc% KA.cmdSlow [39]) (rv_pc% KA.cmdSlow [40]) ⟨q,m⟩
        (.load .ld 8 2 16) b.ram).bind (suffixRun cmdSlow_at29 11 b.ram) := by kernel_rfl
  rw [e1,load (op := .ld) (r := (values r a n).set 1 slowRet) (d := 8) (rs := 2) (k := 16)
    (va := sp+16) (a := stackPA+16) rfl rfl (p.legal (sp+16) 8) h.s0 (by decide),Option.bind_some]
  change suffixRun cmdSlow_at29 11 b.ram ((rv_pc% KA.cmdSlow [40]),⟨((values r a n).set 1 slowRet).set 8 (r.get 8),m⟩) = _
  have e2 (q : RegMap) : suffixRun cmdSlow_at29 11 b.ram ((rv_pc% KA.cmdSlow [40]),⟨q,m⟩) =
      (Act.run (rv_pc% KA.cmdSlow [40]) (rv_pc% KA.cmdSlow [41]) ⟨q,m⟩
        (.load .ld 9 2 8) b.ram).bind (suffixRun cmdSlow_at29 12 b.ram) := by kernel_rfl
  rw [e2,load (op := .ld) (r := ((values r a n).set 1 slowRet).set 8 (r.get 8)) (d := 9) (rs := 2) (k := 8)
    (va := sp+8) (a := stackPA+8) rfl rfl (p.legal (sp+8) 8) h.s1 (by decide),Option.bind_some]
  have done : suffixRun cmdSlow_at29 12 b.ram ((rv_pc% KA.cmdSlow [41]),
      ⟨(((values r a n).set 1 slowRet).set 8 (r.get 8)).set 9 (r.get 9),m⟩) =
      some (slowRet,⟨returned r a n,m⟩) := by kernel_rfl
  exact done

theorem cache (p : Plan b allowHigh) (space : Space b m) (h : Word m earlyPA 4 2)
    (cmd : Word m pa 4 0) (hs : r.get 2 = KernelInit.linked.second) :
    ∃ q : RegMap, program.run b.ram Logger.start ⟨r,m⟩ Geometry.Selection.commandBlocks =
      some (Logger.levelPC,⟨q,completed r m⟩) ∧ q.get 10 = KA.cmdOnce+1 ∧
      q.get 2 = r.get 2 ∧ q.get 3 = r.get 3 := by
  have pre := transfer (miss p space cmd r)
    (first (save p space hs) (first (k := 0) (take _ cmd r) rfl))
  have mem : Space b (locked r m) := space.transport (runShape pre)
  have he : Word (locked r m) earlyPA 4 2 :=
    other ((stackWrites r m).keep h (by decide +kernel)) (by decide +kernel) _
  obtain ⟨a,n,call⟩ := parse p mem he r
  have endCall : program.step b.ram Logger.afterCall ⟨command r a n,locked r m⟩ =
      some (slowRet,⟨returned r a n,completed r m⟩) :=
    (publishCache p mem r a n).trans (restore p (restoredSlots space r) a n)
  have tail : program.step b.ram slowRet ⟨returned r a n,completed r m⟩ =
      some (Logger.levelPC,⟨returned r a n,completed r m⟩) := by kernel_rfl
  exact ⟨_,transfer (transfer pre call) (first endCall (first (k := 0) tail rfl)),rfl,hs.symm,rfl⟩

end M0.Runtime.Allocation.Log
