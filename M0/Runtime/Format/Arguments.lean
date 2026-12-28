import M0.Runtime.Format.Separator

/-! The next two log arguments are a slice and a nested Arguments
value. Include only executed rows. The slice is empty, so its data
pointer never needs to be valid for a load. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D M0.Early M0.Mapped FrameMeta
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 5200000

def strPC := KA.writeLog + 0x54 + 0x7000 + 0x226
def nestedPC := KA.writeLog + 0x64 + 0x7000 + 0x20c
def strDisplay := padPC + 0x84c
def argsDisplay := KA.fmtWrite + 0x2c2

def callbacks : Binary.Snapshot :=
  [⟨nestedPC.toNat,30,0x77c300670000f317863a85b68532872e65146110478300670000f3176108⟩,
   ⟨argsDisplay.toNat,18,0xd343006700000317853a65146110658c6198⟩,
   ⟨strDisplay.toNat,16,0x7ac30067fffff3178636853285aa86ae⟩]

def afterText : List Site := rv_sites% snapshot [literalPC,KA.fmtWrite+0x88]
def atTag : List Site := rv_sites% snapshot [KA.fmtWrite+0x62,KA.fmtWrite+0x6c] ++ choose
def afterArg : List Site := rv_sites% snapshot [returnPC,KA.fmtWrite+0x62]
def str : List Site := rv_sites% callbacks [strPC,strPC+20] ++
  rv_sites% callbacks [strDisplay,strDisplay+16]
def empty : List Site := rv_sites% calls [writerPC,writerPC+2] ++
  rv_sites% loopSnapshot [writerPC+0x22,writerPC+0x26]
def nested : List Site := rv_sites% callbacks [nestedPC,strPC] ++
  rv_sites% callbacks [argsDisplay,argsDisplay+18]

def nextSites := afterText ++ (atTag ++ (invoke ++ (str ++ (padding ++ (emit ++
  (empty ++ (afterArg ++ (atTag ++ (invoke ++ nested)))))))))

structure Tags (img : Image) : Prop where
  second : Literal img (formatString+4) 1 0xc0
  third : Literal img (formatString+5) 1 0xc0

def afterLiteral (r : RegMap) (w : PAddr) := sent (colonRequest r 0) (formatString+4) w

theorem dropValue (r : RegMap) (v w : PAddr) :
    sent (colonRequest r v) (formatString+4) w = afterLiteral r w := by
  funext i
  by_cases hi : i = 11
  · subst i
    kernel_rfl
  have eq : afterLevel r v i = afterLevel r 0 i := by
    simp only [afterLevel,sent,RegMap.set,ite_eq_right hi]
  simp only [afterLiteral,colonRequest,short,sent,RegMap.set,eq]

theorem pushed_above (r : RegMap) (st : Bytes) (j : Nat) (hi : 0x3d80 ≤ j) :
    pushed r st j = st j := by
  unfold pushed
  rw [outside _ _ _ _ _ (by decide) (Or.inr (by omega))]
  unfold formatter
  rw [write,ite_eq_right (by omega),write,ite_eq_right (by omega),write,ite_eq_right (by omega)]

theorem buffer_above (r : RegMap) (st : Bytes) (j : Nat) (hi : 0x3d80 ≤ j) :
    buffer r st j = st j :=
  (pushed_above _ _ _ hi).trans (untouched _ _ _ (Or.inr hi))

def chooseTag (r : RegMap) (pos : PAddr) :=
  ((((r.set 20 0xc0).set 12 pos).set 10 0xc000000000000000).set 19 (pos+1))

def second (r : RegMap) (v : PAddr) :=
  chooseTag ((afterLiteral r v).set 19 (formatString+4)) (formatString+4)

variable {img : Image} {st : Bytes} {rest : Memory} {b : BootConfig}

theorem toSecond (r : RegMap) (v : PAddr) (tags : Tags img)
    (ro : ReadOnly img (Node.Cpus.memory st rest)) :
    Early.run literalPC (frame (afterLiteral r v) st rest) (afterText ++ atTag) Allocation.imageBank =
      some (KA.fmtWrite+0x46,frame (second r v) st rest) := by
  have prepare : Early.run literalPC (frame (afterLiteral r v) st rest) afterText Allocation.imageBank =
      some (KA.fmtWrite+0x62,frame ((afterLiteral r v).set 19 (formatString+4)) st rest) := by kernel_rfl
  apply chain prepare
  dsimp only [atTag,List.cons_append,List.nil_append]
  rw [load .lbu 20 19 0 (formatString+4) (KA.fmtWrite+0x66) (tags.second.word ro)]
  show Early.run _ _ _ _ = some _
  kernel_rfl

end M0.Runtime.Format.Console
