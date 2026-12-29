import M0.Certificates.Checks.ISA.Apply
import M0.Certificates.Checks.Topology

/-! Saved registers and stack facts of the ISA caller at the cpu-map
loop head. The two paths share the iterator and retain different scratch
cells of the final CPU. The exit retains no moving cursor in registers. -/
namespace M0.Runtime.Reloc.Pattern.ISA
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Tail
open Topology

private def reanchor (a : Topology.Slice) (c : Fact) : Fact :=
  let v := match c.value with
    | .ptr ⟨.body,k⟩ => Arg.ptr ⟨.prior,k⟩
    | .lit ⟨.remaining,k⟩ => Arg.lit ⟨.priorRoom,k⟩
    | .ptr ⟨.tail,k⟩ => Arg.ptr (a.root.shift (k-24))
    | .lit ⟨.tailRoom,k⟩ => Arg.lit (a.total.shift (k-followingRoom))
    | _ => c.value
  { c with value := v }

private def saved (off : Bool) (a : Topology.Slice) : Facts :=
  let cs := if off then entry.cells else resume.cells
  let rest := if off then
      (cs.drop 50).take 7 ++ (cs.drop 58).take 5 ++ (cs.drop 64).take 6 ++ cs.drop 76
    else
      cs.take 1 ++ (cs.drop 2).take 1 ++ (cs.drop 4).take 10 ++ (cs.drop 26).take 5 ++
      (cs.drop 36).take 4 ++ (cs.drop 68).take 20 ++ (cs.drop 98).take 11 ++ cs.drop 111
  [⟨0x3c20,8,if off then .ptr ⟨.prior,12⟩ else .literal 111⟩,
   ⟨0x3c40,8,.literal 1⟩,⟨0x3e50,8,.literal 7⟩,⟨0x3e48,8,.ptr (a.root.shift 4)⟩] ++
   rest.map (reanchor a)

def headSnap (off : Bool) (a : Topology.Slice) : Snapshot :=
  ⟨headPC,
   [.reg 0, .literal (rv_pc% KA.skipNode [127]), .literal (KA.sp - 0x430),
    .reg 3, .reg 4, .literal 4,
    .literal 240, .literal 48, .literal (KA.sp - 0x2c8),
    .literal KA.deviceTree, .lit a.left, .ptr a.cursor,
    .literal 2, .literal 0x2000000, .literal 0x2000000,
    .literal 0, .literal 0, .literal 0xff00,
    .literal 0x1000000, .literal 3, .literal KA.deviceTree,
    .ptr (a.root.shift 12), .lit a.total, .lit ⟨.roomAfter .platform,-484⟩,
    .ptr a.root, .lit (a.total.shift (-12)), .ptr ⟨.afterField .platform,488⟩,
    .literal 4, .literal (-65), .literal (-64),
    .literal 244, .literal (-113)],
   [⟨0x3b88,4,.literal 2⟩, ⟨0x3d40,8,.lit a.left⟩,
    ⟨0x3d38,8,.ptr a.cursor⟩, ⟨0x3ba0,8,.literal 4⟩,
    ⟨0x3b98,8,.ptr (a.cursor.shift (-8))⟩, ⟨0x3b90,8,.literal 3⟩,
    ⟨0x3b20,8,.literal 0⟩, ⟨0x3b30,8,.literal 3⟩,
    ⟨0x3b28,8,.ptr ⟨.names,0x10b⟩⟩, ⟨0x3ac0,8,.literal 4⟩,
    ⟨0x3ac8,8,.ptr ⟨.afterField .platform,488⟩⟩, ⟨0x3ad0,8,.lit (a.total.shift (-12))⟩,
    ⟨0x3ad8,8,.ptr a.root⟩, ⟨0x3ae0,8,.lit ⟨.roomAfter .platform,-484⟩⟩,
    ⟨0x3ae8,8,.lit a.total⟩, ⟨0x3af0,8,.ptr (a.root.shift 12)⟩,
    ⟨0x3af8,8,.literal KA.deviceTree⟩, ⟨0x3b00,8,.literal 3⟩,
    ⟨0x3b08,8,.ptr (a.cursor.shift (-8))⟩, ⟨0x3b10,8,.literal 4⟩,
    ⟨0x3b18,8,.literal (KA.sp - 0x478)⟩, ⟨0x3b38,8,.literal (rv_pc% KA.nodeProperty [86])⟩,
    ⟨0x3b60,8,.literal 0x3000000⟩, ⟨0x3b68,8,.literal KA.deviceTree⟩,
    ⟨0x3b70,8,.literal (KA.sp - 0x2c8)⟩, ⟨0x3b78,8,.literal (rv_pc% KA.skipNode [95])⟩,
    ⟨0x3b40,8,.lit ⟨.roomAfter .platform,-484⟩⟩, ⟨0x3b48,8,.lit a.total⟩,
    ⟨0x3b50,8,.ptr (a.root.shift 12)⟩, ⟨0x3b58,8,.literal KA.deviceTree⟩,
    ⟨0x3ba8,8,.literal 3⟩, ⟨0x3bb0,8,.literal 0x1000000⟩,
    ⟨0x3bb8,8,.literal KA.deviceTree⟩, ⟨0x3bc0,8,.literal (KA.sp - 0x2c8)⟩,
    ⟨0x3bc8,8,.literal (rv_pc% KA.skipNode [127])⟩, ⟨0x3bd8,8,.literal 0⟩,
    ⟨0x3be8,8,.literal 8⟩, ⟨0x3be0,8,.ptr (a.root.shift 16)⟩,
    ⟨0x3b80,8,.lit (a.total.shift (-12))⟩, ⟨0x3bf8,8,.literal 3⟩,
    ⟨0x3c00,8,.literal 0x1000000⟩, ⟨0x3c08,8,.literal KA.deviceTree⟩,
    ⟨0x3c10,8,.literal (KA.sp - 0x2c8)⟩, ⟨0x3c18,8,.literal (rv_pc% KA.skipNode [127])⟩,
    ⟨0x3c28,8,.literal 0⟩, ⟨0x3c38,8,.literal 7⟩,
    ⟨0x3c30,8,.ptr (a.root.shift 4)⟩, ⟨0x3bd0,8,.lit (a.total.shift (-12))⟩,
    ⟨0x3bf0,8,.ptr (a.root.shift 12)⟩, ⟨0x3c48,8,.literal 7⟩,
    ⟨0x3c50,8,.ptr (a.root.shift 4)⟩, ⟨0x3c58,8,.literal 1⟩,
    ⟨0x3c60,8,.literal (KA.sp - 0x2c8)⟩, ⟨0x3c68,8,.literal (rv_pc% KA.extensionInit [142])⟩] ++ saved off a⟩

def endSnap (off : Bool) (a : Topology.Slice) : Snapshot :=
  let cs := (headSnap off a).cells
  ⟨(rv_pc% KA.extensionInit [610]),
   [.reg 0, .literal (rv_pc% KA.extensionInit [78]), .literal (KA.sp - 0x390),
    .reg 3, .reg 4, .literal 4,
    .literal 240, .literal 48, .literal (KA.sp - 0x2c8),
    .literal 1, .literal 1, .literal 2,
    .literal 2, .literal 0, .literal 0x2000000,
    .literal 0, .literal 0, .literal 0xff00,
    .ptr (a.root.shift 4), .literal 7, .literal KA.deviceTree,
    .ptr (a.root.shift 12), .lit a.total, .lit ⟨.roomAfter .platform,-484⟩,
    .ptr a.root, .lit (a.total.shift (-12)), .ptr ⟨.afterField .platform,488⟩,
    .literal 4, .literal (-65), .literal (-64),
    .literal 244, .literal (-113)],
   [⟨0x3e89,1,.literal 1⟩, ⟨0x3e68,8,.literal 7⟩,
    ⟨0x3c10,8,.ptr ⟨.afterField .platform,488⟩⟩, ⟨0x3c18,8,.lit (a.total.shift (-12))⟩,
    ⟨0x3c20,8,.ptr a.root⟩, ⟨0x3c28,8,.lit ⟨.roomAfter .platform,-484⟩⟩,
    ⟨0x3c30,8,.lit a.total⟩, ⟨0x3c38,8,.ptr (a.root.shift 12)⟩,
    ⟨0x3c40,8,.literal KA.deviceTree⟩, ⟨0x3c48,8,.literal 7⟩,
    ⟨0x3c50,8,.ptr (a.root.shift 4)⟩, ⟨0x3c58,8,.literal 1⟩,
    ⟨0x3c60,8,.literal (KA.sp - 0x2c8)⟩, ⟨0x3c68,8,.literal (rv_pc% KA.extensionInit [156])⟩,
    ⟨0x3e80,1,.literal 1⟩, ⟨0x3e78,8,.literal 0x4000000040⟩,
    ⟨0x3e70,8,.literal 7⟩, ⟨0x3e60,8,.literal 7⟩,
    ⟨0x3e58,8,.ptr (a.root.shift 4)⟩, ⟨0x3e50,8,.literal 7⟩,
    ⟨0x3e48,8,.literal 0⟩, ⟨0x3d40,8,.lit (a.left.shift (-8))⟩,
    ⟨0x3d38,8,.ptr (a.cursor.shift 8)⟩, ⟨0x3bd8,4,.literal 2⟩] ++
   cs.take 1 ++ (cs.drop 3).take 1 ++ (cs.drop 4).take 15 ++
   (cs.drop 19).take 16 ++ (cs.drop 36).take 6 ++ (cs.drop 47).take 2 ++
   (if off then (cs.drop 58).take 5 ++ cs.drop 70 else
    (cs.drop 58).take 1 ++ (cs.drop 60).take 2 ++ (cs.drop 63).take 7 ++ cs.drop 75)⟩

end Tail
end M0.Runtime.Reloc.Pattern.ISA
