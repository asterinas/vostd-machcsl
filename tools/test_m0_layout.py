"""Layout regressions for the two M0 candidate generators. No kernel build required."""

import unittest
from types import SimpleNamespace
from unittest.mock import patch

import m0_boot_trace as boot
import m0_rust_trace as rust


class LayoutTests(unittest.TestCase):
    def variants(self, first, widths, *, extra=False):
        # Move f across g and change the size of the first instruction.
        symbols = {"f": first, "g": 0x2000}
        anchors = {address: name for name, address in symbols.items()}
        positions = {"f": widths, "g": (0, 4)}
        with patch.multiple(boot, SYMBOLS=symbols, POSITIONS=positions, ANCHORS=anchors,
                            SPECIAL={}, SUPPLEMENTAL_BLOCKS={}):
            f = (first + widths[1], first + widths[2])
            g = (0x2000, 0x2004)
            observed = [g, f] if first > 0x2000 else [f, g]
            supplemental = [(first, f[0])] if extra else []
            spans = boot.named_blocks(observed, supplemental)
            windows = {a: ("KA.snapshot", 0) for a, _ in spans}
            return boot.render_part(spans, windows), boot.render_table(spans, [])

    def test_reorder_and_change_width(self):
        left, before = self.variants(0x1000, (0, 2, 6))
        right, after = self.variants(0x3000, (0, 4, 8))
        self.assertEqual(left, right)
        self.assertLess(before.index(".leaf f_at1"), before.index(".leaf g_at0"))
        self.assertGreater(after.index(".leaf f_at1"), after.index(".leaf g_at0"))
        extended, _ = self.variants(0x3000, (0, 4, 8), extra=True)
        for block in ("f_at0", "f_at1", "g_at0"):
            self.assertEqual(extended.count(f"def {block} :"), 1)

    def test_invalid_boundaries(self):
        with patch.multiple(boot, SYMBOLS={"f": 100}, ANCHORS={100: "f"},
                            POSITIONS={"f": (0, 4, 6)}):
            self.assertEqual(boot.named_blocks([(100, 104)], [(100, 104)]), [(100, 104)])
            for spans in [[(102, 104)], [(106, 108)], [(100, 100)], [(100, 104), (100, 106)]]:
                with self.assertRaises(ValueError):
                    boot.named_blocks(spans, [])
            self.assertEqual(boot.shared_suffixes([(100, 106), (104, 106)]), {104})
            with self.assertRaises(ValueError):
                boot.shared_suffixes([(100, 105), (104, 106)])

    def test_sparse_read_only_data(self):
        # Both clusters move with the actual reads. No section split is prescribed.
        base = rust.RO
        mem = {base + i: n for i, n in [(7, 1), (8, 2), (900, 3)]}
        m = SimpleNamespace(loads=set(mem), mem=mem, ro_end=base + 1024)
        code = rust.ro_samples(m, "a", "b")
        self.assertIn("⟨0x7, 0x2,", code)
        self.assertIn("0x201⟩", code)
        self.assertIn("⟨0x384, 0x1,", code)
        self.assertIn("def roSize : Nat := 0x400", rust.ro_size(m))

    def test_isa_strings_can_move_independently(self):
        pc = rust.KA["roStart"]
        mem = {}

        def put(offset, value, length=8):
            mem.update(enumerate(value.to_bytes(length, "little"), rust.RO + offset))

        put(0, 0x597, 4)  # auipc a1, 0
        put(4, 0x08058b13, 4)  # addi s6, a1, 128
        for i, (offset, name) in enumerate([(340, b"sstc"), (64, b"svadu")]):
            put(128 + 32 * i, pc + offset)
            put(136 + 32 * i, len(name))
            mem.update(enumerate(name, rust.RO + offset))
        machine = SimpleNamespace(mem=mem, ro_end=rust.RO + 512)
        with patch.object(rust, "site", side_effect=lambda _, i: pc + 4 * (i - 247)):
            names = rust.isa_names(machine)
            self.assertIn(f"def sstc : BitVec 64 := {pc + 340:#x}", names)
            self.assertIn(f"def svadu : BitVec 64 := {pc + 64:#x}", names)
            put(128, pc + 511)
            with self.assertRaisesRegex(ValueError, "slice"):
                rust.isa_names(machine)


if __name__ == "__main__":
    unittest.main()
