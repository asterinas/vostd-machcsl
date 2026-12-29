import M0.Certificates.LinkedKeys
import M0.Certificates.Checks.Core

/-! Reference read footprint for the CPU subtree iterator. Each
entry is a proposed observation, checked against the actual FDT, ELF and
mask. The index is only a lookup optimization. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768


structure Probe where
  addr : Arg
  op : Load
  result : Arg

structure Footprint where
  index : Arg → Nat
  buckets : List (List Probe)

namespace Probe
private def body (i : PAddr) (op : Load) (x : PAddr) : Probe :=
  ⟨.ptr ⟨.body,i⟩,op,.literal x⟩
private def names (i : PAddr) (op : Load) (x : PAddr) : Probe :=
  ⟨.ptr ⟨.names,i⟩,op,.literal x⟩
private def digit (i : PAddr) (a : Axis) (op : Load) : Probe :=
  ⟨.ptr ⟨.body,i⟩,op,.lit ⟨a,1⟩⟩

private def suffixReads : Form → List Probe
  | .one => [body 9 .lbu 0]
  | .two => [digit 9 .second .lb, digit 9 .second .lbu, body 10 .lbu 0]
  | .three => [digit 9 .second .lb, digit 9 .second .lbu, digit 10 .third .lb,
               digit 10 .third .lbu, body 11 .lbu 0]

/-- Positions in the strings block include the four-byte alignment residue. -/
def table (form : Form) : List (List Probe) :=
  [[⟨.literal KA.deviceTree,.ld,.ptr (Word.val 0)⟩, ⟨.literal (KA.deviceTree+8),.ld,.lit ⟨.fileSize,438⟩⟩, ⟨.literal (KA.deviceTree+28),.lwu,.lit ⟨.names,4⟩⟩, ⟨.literal (KA.deviceTree+48),.lwu,.lit ⟨.stringBytes,434⟩⟩,
     ⟨.literal LinkedKeys.asciiMask,.ld,.literal 0x8080808080808080⟩],
   suffixReads form ++ [body 0 .lbu 0, body 1 .lbu 0, body 2 .lbu 0, body 3 .lb 1,
     body 4 .lb 99, body 4 .lbu 99, body 5 .lb 112, body 5 .lbu 112,
     body 6 .lb 117, body 6 .lbu 117, body 7 .lb 64, body 7 .lbu 64,
     digit 8 .digit .lb, digit 8 .digit .lbu, body 12 .lbu 0,
     body 13 .lbu 0, body 14 .lbu 0, body 15 .lb 3, names 10 .lb 99,
     names 10 .lbu 99, names 11 .lb 111, names 11 .lbu 111, names 12 .lb 109,
     names 12 .lbu 109, names 13 .lb 112, names 13 .lbu 112, names 14 .lb 97,
     names 14 .lbu 97, names 15 .lb 116, names 15 .lbu 116],
   [body 16 .lbu 0, body 17 .lbu 0, body 18 .lbu 0, body 19 .lb 4,
     body 20 .lbu 0, body 21 .lbu 0, body 22 .lbu 0, body 23 .lb (-39),
     body 28 .lbu 0, body 29 .lbu 0, body 30 .lbu 0, body 31 .lb 3,
     names 16 .lb 105, names 16 .lbu 105, names 17 .lb 98, names 17 .lbu 98,
     names 18 .lb 108, names 18 .lbu 108, names 19 .lb 101, names 19 .lbu 101,
     names 20 .lbu 0],
   [body 32 .lbu 0, body 33 .lbu 0, body 34 .lbu 0, body 35 .lb 4,
     body 36 .lbu 0, body 37 .lbu 0, body 38 .lbu 0, body 39 .lb (-51),
     body 44 .lbu 0, body 45 .lbu 0, body 46 .lbu 0, body 47 .lb 3],
   [body 48 .lbu 0, body 49 .lbu 0, body 50 .lbu 0, body 51 .lb 4,
     body 52 .lbu 0, body 53 .lbu 0, body 54 .lbu 0, body 55 .lb 60,
     body 60 .lbu 0, body 61 .lbu 0, body 62 .lbu 0, body 63 .lb 3],
   [body 64 .lbu 0, body 65 .lbu 0, body 66 .lbu 0, body 67 .lb 5,
     body 68 .lbu 0, body 69 .lbu 0, body 70 .lbu 0, body 71 .lb (-58),
     names 64 .lb 114, names 64 .lbu 114, names 65 .lb 101, names 65 .lbu 101,
     names 66 .lb 103, names 66 .lbu 103, names 67 .lbu 0],
   [body 80 .lbu 0, body 81 .lbu 0, body 82 .lbu 0, body 83 .lb 3,
     body 84 .lbu 0, body 85 .lbu 0, body 86 .lbu 0, body 87 .lb 6,
     body 88 .lbu 0, body 89 .lbu 0, body 90 .lbu 0, body 91 .lb 6],
   [body 100 .lbu 0, body 101 .lbu 0, body 102 .lbu 0, body 103 .lb 3,
     body 104 .lbu 0, body 105 .lbu 0, body 106 .lbu 0, body 107 .lb 4,
     body 108 .lbu 0, body 109 .lbu 0, body 110 .lbu 0, body 111 .lb (-80)],
   [body 116 .lbu 0, body 117 .lbu 0, body 118 .lbu 0, body 119 .lb 3,
     body 120 .lbu 0, body 121 .lbu 0, body 122 .lbu 0, body 123 .lb 4,
     body 124 .lbu 0, body 125 .lbu 0, body 126 .lbu 0, body 127 .lb (-102)],
   [body 132 .lbu 0, body 133 .lbu 0, body 134 .lbu 0, body 135 .lb 3,
     body 136 .lbu 0, body 137 .lbu 0, body 138 .lbu 0, body 139 .lb 121,
     body 140 .lbu 0, body 141 .lbu 0, body 142 .lbu 0, body 143 .lb (-112),
     names 139 .lb 109, names 139 .lbu 109, names 140 .lb 109, names 140 .lbu 109,
     names 141 .lb 117, names 141 .lbu 117, names 142 .lb 45, names 142 .lbu 45,
     names 143 .lb 116, names 143 .lbu 116],
   [names 144 .lb 121, names 144 .lbu 121, names 145 .lb 112, names 145 .lbu 112,
     names 146 .lb 101, names 146 .lbu 101, names 147 .lbu 0, names 148 .lb 114,
     names 148 .lbu 114, names 149 .lb 105, names 149 .lbu 105, names 150 .lb 115,
     names 150 .lbu 115, names 151 .lb 99, names 151 .lbu 99, names 152 .lb 118,
     names 152 .lbu 118, names 153 .lb 44, names 153 .lbu 44, names 154 .lb 105,
     names 154 .lbu 105, names 155 .lb 115, names 155 .lbu 115, names 156 .lb 97,
     names 156 .lbu 97, names 157 .lbu 0, names 158 .lb 114, names 158 .lbu 114,
     names 159 .lb 105, names 159 .lbu 105],
   [names 160 .lb 115, names 160 .lbu 115, names 160 .ld 7885629650636268403, names 161 .lbu 99,
     names 162 .lbu 118, names 163 .lbu 44, names 164 .lbu 99, names 165 .lbu 98,
     names 166 .lbu 111, names 167 .lbu 109, names 168 .lbu 45, names 168 .ld 8299407763129000493,
     names 169 .lbu 98, names 170 .lbu 108, names 171 .lbu 111, names 172 .lbu 99,
     names 173 .lbu 107, names 174 .lbu 45, names 175 .lbu 115],
   [names 176 .lb 105, names 176 .lbu 105, names 177 .lb 122, names 177 .lbu 122,
     names 178 .lb 101, names 178 .lbu 101, names 179 .lbu 0, names 180 .lb 114,
     names 180 .lbu 114, names 181 .lb 105, names 181 .lbu 105, names 182 .lb 115,
     names 182 .lbu 115, names 183 .lb 99, names 183 .lbu 99, names 184 .lb 118,
     names 184 .lbu 118, names 184 .ld 7074445208479542390, names 185 .lbu 44, names 186 .lbu 99,
     names 187 .lbu 98, names 188 .lbu 111, names 189 .lbu 122, names 190 .lbu 45,
     names 191 .lbu 98],
   [names 192 .lbu 108, names 192 .ld 8820707984094228332, names 193 .lbu 111, names 194 .lbu 99,
     names 195 .lbu 107, names 196 .lbu 45, names 197 .lbu 115, names 198 .lbu 105,
     names 199 .lbu 122, names 200 .lb 101, names 200 .lbu 101, names 201 .lbu 0,
     names 202 .lb 115, names 202 .lbu 115, names 203 .lb 116, names 203 .lbu 116,
     names 204 .lb 97, names 204 .lbu 97, names 205 .lb 116, names 205 .lbu 116,
     names 206 .lb 117, names 206 .lbu 117, names 207 .lb 115, names 207 .lbu 115],
   [names 208 .lbu 0, names 209 .lb 100, names 209 .lbu 100, names 210 .lb 101,
     names 210 .lbu 101, names 211 .lb 118, names 211 .lbu 118, names 212 .lb 105,
     names 212 .lbu 105, names 213 .lb 99, names 213 .lbu 99, names 214 .lb 101,
     names 214 .lbu 101, names 215 .lb 95, names 215 .lbu 95, names 216 .lb 116,
     names 216 .lbu 116, names 217 .lb 121, names 217 .lbu 121, names 218 .lb 112,
     names 218 .lbu 112, names 219 .lb 101, names 219 .lbu 101, names 220 .lbu 0,
     names 221 .lb 112, names 221 .lbu 112, names 222 .lb 104, names 222 .lbu 104,
     names 223 .lb 97, names 223 .lbu 97],
   [names 224 .lb 110, names 224 .lbu 110, names 225 .lb 100, names 225 .lbu 100,
     names 226 .lb 108, names 226 .lbu 108, names 227 .lb 101, names 227 .lbu 101,
     names 228 .lbu 0, names 229 .lb 105, names 229 .lbu 105, names 230 .lb 110,
     names 230 .lbu 110, names 231 .lb 116, names 231 .lbu 116, names 232 .lb 101,
     names 232 .lbu 101, names 232 .ld 7146496210062439013, names 233 .lbu 114, names 234 .lbu 114,
     names 235 .lbu 117, names 236 .lbu 112, names 237 .lbu 116, names 238 .lbu 45,
     names 239 .lbu 99],
   [names 240 .lbu 111, names 240 .ld 7308335521232875119, names 241 .lbu 110, names 242 .lbu 116,
     names 243 .lbu 114, names 244 .lbu 111, names 245 .lbu 108, names 246 .lbu 108,
     names 247 .lbu 101, names 248 .lb 114, names 248 .lbu 114, names 249 .lbu 0,
     names 250 .lb 35, names 250 .lbu 35, names 251 .lb 105, names 251 .lbu 105,
     names 252 .lb 110, names 252 .lbu 110, names 253 .lb 116, names 253 .lbu 116,
     names 254 .lb 101, names 254 .lbu 101, names 255 .lb 114, names 255 .lbu 114],
   [body 268 .lbu 0, body 269 .lbu 0, body 270 .lbu 0, body 271 .lb 3,
     names 256 .lb 114, names 256 .lbu 114, names 257 .lb 117, names 257 .lbu 117,
     names 258 .lb 112, names 258 .lbu 112, names 259 .lb 116, names 259 .lbu 116,
     names 260 .lb 45, names 260 .lbu 45, names 261 .lb 99, names 261 .lbu 99,
     names 262 .lb 101, names 262 .lbu 101, names 263 .lb 108, names 263 .lbu 108,
     names 264 .lb 108, names 264 .lbu 108, names 265 .lb 115, names 265 .lbu 115,
     names 266 .lbu 0],
   [body 272 .lbu 0, body 273 .lbu 0, body 274 .lbu 0, body 275 .lb 11,
     body 276 .lbu 0, body 277 .lbu 0, body 278 .lbu 0, body 279 .lb (-121)],
   [body 292 .lbu 0, body 293 .lbu 0, body 294 .lbu 0, body 295 .lb 1,
     body 296 .lb 105, body 296 .lbu 105, body 296 .ld 8103508940177043049, body 297 .lbu 110,
     body 298 .lbu 116, body 299 .lbu 101, body 300 .lbu 114, body 301 .lbu 114,
     body 302 .lbu 117, body 303 .lbu 112],
   [body 304 .lbu 116, body 304 .ld 8030609103219010932, body 305 .lbu 45, body 306 .lbu 99,
     body 307 .lbu 111, body 308 .lbu 110, body 309 .lbu 116, body 310 .lbu 114,
     body 311 .lbu 111, body 312 .lb 108, body 312 .lbu 108, body 313 .lb 108,
     body 313 .lbu 108, body 314 .lb 101, body 314 .lbu 101, body 315 .lb 114,
     body 315 .lbu 114, body 316 .lbu 0],
   [body 320 .lbu 0, body 321 .lbu 0, body 322 .lbu 0, body 323 .lb 3,
     body 324 .lbu 0, body 325 .lbu 0, body 326 .lbu 0, body 327 .lb 4,
     body 328 .lbu 0, body 329 .lbu 0, body 330 .lbu 0, body 331 .lb (-10)],
   [body 336 .lbu 0, body 337 .lbu 0, body 338 .lbu 0, body 339 .lb 3,
     body 340 .lbu 0, body 341 .lbu 0, body 342 .lbu 0, body 343 .lb 0,
     body 344 .lbu 0, body 345 .lbu 0, body 346 .lbu 0, body 347 .lb (-31),
     body 348 .lbu 0, body 349 .lbu 0, body 350 .lbu 0, body 351 .lb 3],
   [body 352 .lbu 0, body 353 .lbu 0, body 354 .lbu 0, body 355 .lb 15,
     body 356 .lbu 0, body 357 .lbu 0, body 358 .lbu 0, body 359 .lb 6],
   [body 376 .lbu 0, body 377 .lbu 0, body 378 .lbu 0, body 379 .lb 3,
     body 380 .lbu 0, body 381 .lbu 0, body 382 .lbu 0, body 383 .lb 4],
   [body 384 .lbu 0, body 385 .lbu 0, body 386 .lbu 0, body 387 .lb (-39),
     body 392 .lbu 0, body 393 .lbu 0, body 394 .lbu 0, body 395 .lb 2,
     body 396 .lbu 0, body 397 .lbu 0, body 398 .lbu 0, body 399 .lb 2]]

def index : Arg → Nat
  | .ptr w => 1 + w.low.toNat / 16
  | _ => 0

private def kind : Load → Nat
  | .lb => 0 | .lbu => 1 | .lh => 2 | .lhu => 3 | .lw => 4 | .lwu => 5 | .ld => 6

def lookup (book : Footprint) (a : Arg) (op : Load) : Option Arg := do
  let bucket ← book.buckets[book.index a]?
  let q ← bucket.find? fun q => decide (a = q.addr ∧ kind op = kind q.op)
  return q.result

def cpu (form : Form) : Footprint := ⟨index,table form⟩

def find (form : Form) := lookup (cpu form)

def allowed (h : Family.Mask) (op : Load) : Value → Bool
  | .ptr j => decide (h.outside j.toNat op.width)
  | _ => true

variable [Stack.Window]

/-- An empty stack cannot supply any bytes, so a successful read from
this model is independent of all stack contents. -/
def valid (p : Params) (h : Family.Mask) (d : Data) (q : Probe) : Bool :=
  allowed h q.op (q.addr.eval p) &&
    decide (Reloc.fetch d [] q.op (q.addr.eval p) = some (q.result.eval p))

def accepts (book : Footprint) (p : Params) (h : Family.Mask) (d : Data) : Bool :=
  book.buckets.all fun bucket => bucket.all (valid p h d)

private theorem immutable {d : Data} {op : Load} {a x : Value}
    (ok : Reloc.fetch d [] op a = some x) (cs : Cells) :
    Reloc.fetch d cs op a = some x := by
  cases a
  case reg => exact ok
  case ptr => exact ok
  rw [Reloc.fetch] at ok ⊢
  split <;> rename_i ha
  · rw [ite_eq_left ha] at ok
    split <;> rename_i hs
    · rw [ite_eq_left hs] at ok
      simp [peek,narrow,Reloc.lookup] at ok
    rw [ite_eq_right hs] at ok
    exact ok
  rw [ite_eq_right ha] at ok
  exact ok

theorem find_ok {book : Footprint} {p : Params} {h : Family.Mask} {d : Data} {op : Load} {a x : Arg}
    (ok : accepts book p h d = true) (found : lookup book a op = some x) (cs : Cells) :
    allowed h op (a.eval p) = true ∧ Reloc.fetch d cs op (a.eval p) = some (x.eval p) := by
  obtain ⟨bucket,hit,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨q,hq,eq⟩ := Option.bind_eq_some_iff.mp rest
  have tt := List.find?_some hq
  have test : a = q.addr ∧ kind op = kind q.op := of_decide_eq_true tt
  have same : op = q.op := by
    have k := test.2
    revert k
    generalize q.op = u
    cases op <;> cases u <;> simp [kind]
  unfold accepts at ok
  have all := List.all_eq_true.mp ok bucket (List.mem_of_getElem? hit)
  have good := List.all_eq_true.mp all q (List.mem_of_find?_eq_some hq)
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at good
  cases eq
  rw [test.1,same]
  exact ⟨good.1,immutable good.2 cs⟩

end Probe
end M0.Runtime.Reloc.Pattern
