import M0.Runtime.WriteStr.Link
import M0.Runtime.Format.Serial

/-! Resume a partially executed call at the first ECALL checkpoint. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Early M0.Mapped M0.Sbi
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}
    {img : Image} {r : RegMap} {c : MConf} {st : Bytes} {rest : Memory}
    {dest pos limit : PAddr} {byte : BitVec 8} {xs : List (BitVec 8)}

theorem writeSliceWith {K : IProp GF} (access : ∀ cfg, Config (GF := GF) cfg → Access cpu cfg K)
    (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : Allocation.imageBank.Within machine.ram)
    (hw : codeOK img code = true) (hc : Config (GF := GF) c) (hr : Ready c)
    (live : Live dest r pos limit byte)
    (text : readable Allocation.imageBank (Node.Cpus.memory st rest) limit (pos+1) xs) :
    windows img code ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu requestPC ∗
      K ∗ (frame r st rest).own cpu ∗ trap cpu vec ∗ F ∗
      (∀ v, Binary.resumeAt K cpu (post c requestPC) dest
        iprop((frame (sent r limit v) st rest).own cpu ∗ trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  have h := WriteStr.writeSlice (r := r) (m := Node.Cpus.memory st rest)
    (l := WriteStr.writerLayout) (bank := Allocation.imageBank) (img := img)
    access WriteStr.linked hs hd sub hw hc hr live text
  exact h

theorem writeSlice (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : Allocation.imageBank.Within machine.ram)
    (hw : codeOK img code = true) (hc : Config (GF := GF) c) (hr : Ready c)
    (live : Live dest r pos limit byte)
    (text : readable Allocation.imageBank (Node.Cpus.memory st rest) limit (pos+1) xs) :
    windows img code ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu requestPC ∗
      T cpu ∗ (frame r st rest).own cpu ∗ trap cpu vec ∗ F ∗
      (∀ v, resumeAt cpu (post c requestPC) dest
        iprop((frame (sent r limit v) st rest).own cpu ∗ trap cpu vec ∗ F)) ⊢ wpLoop cpu :=
  writeSliceWith (fun _ c => Access.boot cpu c) hs hd sub hw hc hr live text

end M0.Runtime.Format.Console
