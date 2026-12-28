import MachCSL.Binary.Elf

/-! Optional ELF64 symbol metadata. No section table is needed to load an
image. Exact ASCII names include the complete linker name for Rust symbols.
Indices are hints, checked against the original ELF at verification time. -/

namespace MachCSL.Binary

variable [platform : Board]

structure Symbols where
  file : File
  count : Nat
  start : Nat
  size : Nat
  strings : Nat
  length : Nat

/-- Support one ordinary SHT_SYMTAB and its linked SHT_STRTAB. Reject
truncated section tables, extended indices and ambiguous symbol tables. -/
def File.symbols? (f : File) : Option Symbols := do
  let u := readLE f.byte
  let off := u 40 8
  let num := u 60 2
  guard (64 ≤ off && u 58 2 == 64 && 0 < num && num < 0xff00 && off + 64 * num ≤ f.size)
  let [i] := (List.range num).filter (fun i => u (off + 64 * i + 4) 4 == 2) | none
  let pos := off + 64 * i
  let start := u (pos + 24) 8
  let size := u (pos + 32) 8
  let link := u (pos + 40) 4
  guard (u (pos + 56) 8 == 24 && size % 24 == 0 && start + size ≤ f.size)
  guard (0 < link && link < num)
  let str := off + 64 * link
  let strings := u (str + 24) 8
  let length := u (str + 32) 8
  guard (u (str + 4) 4 == 3 && strings + length ≤ f.size)
  return ⟨f, num, start, size / 24, strings, length⟩

private def nameEq (f : File) (p : Nat) : List Char → Bool
  | [] => f.byte p == 0
  | c :: cs => c.toNat > 0 && c.toNat < 128 && f.byte p == c.toNat &&
      nameEq f (p + 1) cs

/-- Only defined symbols with an ordinary section index qualify.
A symbol value is a link-time virtual address, not a physical offset. -/
def Symbols.at? (t : Symbols) (i : Nat) (name : String) : Option (BitVec 64) := do
  guard (i < t.size && !name.isEmpty)
  let u := readLE t.file.byte
  let entry := t.start + 24 * i
  let n := u entry 4
  guard (n + name.toList.length < t.length && nameEq t.file (t.strings + n) name.toList)
  let shndx := u (entry + 6) 2
  guard (0 < shndx && shndx < t.count)
  return BitVec.ofNat 64 (u (entry + 8) 8)

/-- Only the snapshot generator needs a full scan. Clients may explicitly
disambiguate local symbols using a checked index with at?. -/
def Symbols.resolve (t : Symbols) (name : String) : Option (Nat × BitVec 64) := do
  let mut found := none
  for i in [:t.size] do
    if let some a := t.at? i name then
      guard found.isNone
      found := some (i, a)
  found

structure Binding where
  name : String
  index : Nat
  addr : BitVec 64

def Image.checkSymbols (img : Image) (xs : List Binding) : Bool :=
  match img.file.symbols? with
  | none => false
  | some t => xs.all (fun b => t.at? b.index b.name == some b.addr)

end MachCSL.Binary
