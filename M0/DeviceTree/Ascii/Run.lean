import M0.DeviceTree.Ascii.Pop

/-! Full linked execution of from_utf8 on any backed ASCII slice,
including the zero-length case with no reads. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

theorem validate (c : Context) {r : RegMap} {m : Memory} {p : PAddr} {n sp out : Nat}
    (text : Text c.bank m p n) (a : Call r sp out p n) (st : Bytes) :
    ∃ blocks u, program.run c.bank KA.fromUtf8 (frame r st m) blocks =
      some (resultPC,frame u (spill r st (sp-96)) m) ∧ Kept (pushed r sp) u := by
  have save := push c a text.small st m
  split at save
  · exact ⟨_,_,save,.refl _⟩
  obtain ⟨_,_,exec,keep⟩ := scan (r := pushed r sp) text a.ptr a.size (by omega) (spill r st (sp-96))
  exact ⟨_,_,Program.chain save exec,keep⟩

theorem runAt (c : Context) {r : RegMap} {st : Bytes} {m : Memory} {p : PAddr} {n sp out : Nat}
    (text : Text c.bank m p n) (args : Call r sp out p n) :
    ∃ blocks t st', program.run c.bank KA.fromUtf8 (frame r st m) blocks =
      some (r.get 1,frame t st' m) ∧ Result r t st st' sp out p n := by
  obtain ⟨_,u,start,h⟩ := validate c text args st
  have data := fill c args h (spill r st (sp-96)) m
  have last := pop c args h st m
  obtain ⟨tag,base,len⟩ := fields r st sp out p n
  exact ⟨_,_,_,Program.chain (Program.chain start data) last,
    ⟨h.ra,rfl,h.gp,h.tp,h.out,h.ptr,h.len⟩,restored_saved r u,tag,base,len,kept args st⟩

omit w in
theorem run (c : Node.Context) {r : RegMap} {st : Bytes} {m : Memory} {p : PAddr} {n sp out : Nat}
    (text : @Text Stack.Window.initial c.bank m p n) (args : @Call Stack.Window.initial r sp out p n) :
    ∃ blocks t st', program.run c.bank KA.fromUtf8 (Node.frame r st m) blocks =
      some (r.get 1,Node.frame t st' m) ∧ Result r t st st' sp out p n :=
  runAt (w := Stack.Window.initial) c.window text args

end M0.Runtime.Ascii
