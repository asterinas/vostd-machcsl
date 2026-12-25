import MachCSL.BootImage

/-! A bounded ELF64 loader for static RV64 images.
The ELF header and load segments are interpreted by Lean. The boot hart
enters at a physical address with translation off. -/

namespace MachCSL.Binary

variable [platform : Board]
open MachCSL

/-- Little-endian chunks keep the entire file small enough to embed as
Lean literals. Bytes past the end of the last chunk are never loaded. -/
structure File where
  size : Nat
  chunks : List Nat

def chunkSize := 4096

def File.pack (b : ByteArray) : File := Id.run do
  let mut chunks := #[]
  for start in [0:b.size:chunkSize] do
    let stop := min (start + chunkSize) b.size
    let mut word := 0
    for i in [0:stop-start] do
      word := (word <<< 8) + b[stop - 1 - i]!.toNat
    chunks := chunks.push word
  return ⟨b.size, chunks.toList⟩

def File.byte (f : File) (i : Nat) : Nat :=
  if i < f.size then
    let chunk := f.chunks[i / chunkSize]?.getD 0
    (chunk >>> (8 * (i % chunkSize))) % 256
  else 0

def readLE (byte : Nat → Nat) (pos : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => byte pos + 256 * readLE byte (pos + 1) n

structure Segment where
  offset : Nat
  va : Nat
  pa : Nat
  filesz : Nat
  memsz : Nat
  flags : Nat
  align : Nat
  deriving Repr, DecidableEq

def Segment.contains (s : Segment) (p : Nat) : Bool :=
  s.pa ≤ p && p < s.pa + s.memsz

def Segment.disjoint (s t : Segment) : Bool :=
  (s.pa + s.memsz ≤ t.pa || t.pa + t.memsz ≤ s.pa) &&
  (s.va + s.memsz ≤ t.va || t.va + t.memsz ≤ s.va)

def Segment.valid (s : Segment) (size : Nat) (mapping : Nat → Nat → Bool)
    (bank : RamBank := bootMachine.ram) : Bool :=
  s.filesz ≤ s.memsz && s.offset + s.filesz ≤ size &&
  s.va + s.memsz ≤ 2^64 && bank.base ≤ s.pa && s.pa + s.memsz ≤ bank.limit &&
  mapping s.va s.pa &&
  (s.align ≤ 1 || ((s.align &&& (s.align - 1)) == 0 &&
    s.va % s.align == s.offset % s.align && s.pa % s.align == s.offset % s.align))

def Segment.entryOK (s : Segment) (entry : Nat) : Bool :=
  s.va == s.pa && (s.flags &&& 1) == 1 && s.pa ≤ entry && entry + 4 ≤ s.pa + s.filesz

structure Image where
  file : File
  entry : Nat
  segments : List Segment

/-- Header fields are read only after validating the enclosing table.
Reject an interpreter or dynamic linker. Non-loadable metadata is ignored. -/
def File.loadWith (f : File) (mapping : Nat → Nat → Bool)
    (bank : RamBank := bootMachine.ram) : Option Image := do
  guard (0 < bank.size && bank.limit ≤ 2^64)
  let u := readLE f.byte
  guard (f.size ≥ 64 && f.chunks.length == (f.size + chunkSize - 1) / chunkSize)
  guard (u 0 4 == 0x464c457f && u 4 1 == 2 && u 5 1 == 1 && u 6 1 == 1)
  guard (u 16 2 == 2 && u 18 2 == 243 && u 20 4 == 1)
  guard (u 48 4 ≤ 1 && u 52 2 == 64 && u 54 2 == 56)
  let entry := u 24 8
  let phoff := u 32 8
  let count := u 56 2
  guard (64 ≤ phoff && count < 0xffff && phoff + 56 * count ≤ f.size)
  let mut segments := []
  for i in [:count] do
    let p := phoff + 56 * i
    let kind := u p 4
    guard (kind != 2 && kind != 3)
    if kind == 1 then
      let seg : Segment := ⟨u (p+8) 8, u (p+16) 8, u (p+24) 8, u (p+32) 8,
        u (p+40) 8, u (p+4) 4, u (p+48) 8⟩
      guard (seg.valid f.size mapping bank && segments.all (seg.disjoint ·))
      segments := seg :: segments
  guard (entry % 4 == 0 && segments.any (·.entryOK entry))
  return ⟨f, entry, segments.reverse⟩

def Segment.byte (s : Segment) (f : File) (p : Nat) : BitVec 8 :=
  if p - s.pa < s.filesz then BitVec.ofNat 8 (f.byte (s.offset + (p - s.pa))) else 0

/-- Load by physical address. The tail of each segment is zero-filled.
Unmapped RAM is zero in this isolated image, outside the kernel footprint. -/
def Image.boot (img : Image) : BootImage where
  byte p := match img.segments.find? (·.contains p) with
    | some s => s.byte img.file p
    | none => 0

theorem Image.zero_fill (img : Image) (s : Segment) (p : Nat)
    (hs : img.segments.find? (·.contains p) = some s) (h : s.pa + s.filesz ≤ p) :
    img.boot.byte p = 0 := by
  simp [Image.boot, hs, Segment.byte, show ¬ p - s.pa < s.filesz by omega]

def Image.word (img : Image) (p : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (readLE (fun n => (img.boot.byte n).toNat) p 4)

end MachCSL.Binary
