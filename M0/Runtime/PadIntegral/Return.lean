import M0.Code.Advance
import M0.Runtime.PadIntegral.Link

/-! The writer returns to the three-instruction LowerHex epilogue.
The frame pointer and register contents are derived for either call. -/
namespace M0.Runtime.Format.Console.Endpoint
open MachCSL M0.Early M0.Mapped M0.Bare
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

def sent (e : Endpoint) (q : RegMap) (ds : List LowerHex.Byte) (v : PAddr) :=
  WriteStr.result (e.forward q) v ds.reverse

def returned (e : Endpoint) (q : RegMap) (ds : List LowerHex.Byte) (v : PAddr) :=
  (((e.sent q ds v).set 1 e.ret).set 2 (e.sp+32))

structure Registers (e : Endpoint) (r u : RegMap) : Prop where
  ok : u.get 10 = 0
  ra : u.get 1 = e.ret
  sp : u.get 2 = e.sp+32
  gp : u.get 3 = r.get 3
  s0 : u.get 8 = r.get 8
  s1 : u.get 9 = r.get 9
  s3 : u.get 19 = r.get 19
  s7 : u.get 23 = r.get 23
  s10 : u.get 26 = r.get 26
  s11 : u.get 27 = r.get 27

variable {e : Endpoint} {q r : RegMap} {ds : List LowerHex.Byte} {x : PAddr} {m : Memory}

theorem regs (out : LowerHex.Output hexLayout e.buffer r x q ds) (v : PAddr) :
    Registers e r (e.returned q ds v) := by
  unfold returned sent
  cases ds.reverse <;>
    exact ⟨rfl,rfl,rfl,out.keep 3 (by decide) (by decide),out.keep 8 (by decide) (by decide),
      out.keep 9 (by decide) (by decide),out.keep 19 (by decide) (by decide),
      out.keep 23 (by decide) (by decide),out.keep 26 (by decide) (by decide),
      out.keep 27 (by decide) (by decide)⟩

private theorem pop (valid : Valid e) (u : RegMap) (st : Bytes) (sp : u.get 2 = e.sp)
    (word : Report.Word (Node.Cpus.memory st m) (physical (e.sp+24)) 8 e.ret) :
    Early.run hexReturn (frame u st m) hexExit Allocation.imageBank =
      some (e.ret,frame ((u.set 1 e.ret).set 2 (e.sp+32)) st m) := by
  unfold hexExit
  rw [load .ld 1 2 24 (e.sp+24) (rv_next% hexReturn [1]) word (by rw [effective,sp]; rfl)
    (hl := valid.legal)]
  change some (withWord e.ret (fun a => jumpPc (a+0#64)),
    frame ((u.set 1 e.ret).set 2 (applyWord (· + ·) (u.get 2) 32)) st m) = _
  rw [withWord_eq,BitVec.add_zero,valid.even,applyWord_eq,sp]

theorem exit (valid : Valid e) (st : Bytes) (q : RegMap) (size : ds.length ≤ 16) (v : PAddr) :
    Early.run hexReturn (frame (e.sent q ds v) (e.output q st ds) m) hexExit Allocation.imageBank =
      some (e.ret,frame (e.returned q ds v) (e.output q st ds) m) := by
  apply pop valid _ _ _ (returnWord valid st q size)
  unfold sent
  cases ds.reverse <;> rfl

theorem target (out : LowerHex.Output hexLayout e.buffer r x q ds) :
    WriteStr.target (e.forward q) = hexReturn := by
  change jumpPc (q.get 1) = _
  rw [out.ra]
  kernel_rfl

theorem after (out : LowerHex.Output hexLayout e.buffer r x q ds) (c : MConf) :
    WriteStr.after WriteStr.writerLayout c ds.reverse = Sbi.post c requestPC := by
  have := out.nonempty
  cases h : ds.reverse with
  | cons => rfl
  | nil => simp at h; simp [h] at this

end M0.Runtime.Format.Console.Endpoint
