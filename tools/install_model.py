"""Install only the generated Lean modules. Lake handles dependencies at the project root."""
import argparse
from pathlib import Path

MODEL = Path(__file__).resolve().parents[1] / "model"
OUTPUT = MODEL / "Lean_RV64D"


def replace_once(text: str, before: str, after: str) -> str:
    if text.count(before) != 1:
        raise ValueError("review the reservation interface in the generated model")
    return text.replace(before, after)


def adjust(name: str, text: str) -> str:
    # Read WRS validity through ArchSem at each parked step. Keep the
    # register numbers of every generated register unchanged.
    if name == "Defs.lean":
        text = replace_once(
            text,
            "  | fp_rounding_global\n  deriving DecidableEq, Hashable, Repr",
            "  | fp_rounding_global\n  | reservation_valid\n  deriving DecidableEq, Hashable, Repr",
        )
        last_type = "  | .fp_rounding_global => (BitVec 5)"
        text = replace_once(text, last_type, last_type + "\n  | .reservation_valid => Bool")
    if name == "Step.lean":
        entry = " (exit_wait : Bool) : SailM Step := do\n"
        check = "  if ((← (shouldWakeForInterrupt ()))"
        text = replace_once(
            text, entry + check, entry + "  let reservationValid ← valid_reservation ()\n" + check
        )
        text = replace_once(
            text,
            "match (wr, (valid_reservation ()), exit_wait) with",
            "match (wr, reservationValid, exit_wait) with",
        )
    # Keep the platform hooks and Sail externs inside the model namespace.
    if name == "RiscvExtras.lean":
        text = text.replace("open LeanRV64D\n", "namespace LeanRV64D\n", 1)
        start = text.index("-- Platform definitions")
        end = text.index("-- Floats", start)
        text = text[:start] + text[end:]
        text = text.replace("import LeanRV64D.Defs", "import LeanRV64D.PlatformHooks")
        text = text.rstrip() + "\n\nend defs\nend LeanRV64D\n"
    if name == "PlatformConfig.lean":
        # The upstream termination measure assigns rank 2 to both callers
        # and callees in two cases. Refine the ranking only, leaving the
        # generated currentlyEnabled computation unchanged.
        needle = "def currentlyEnabled_measure (ext : extension) : Int :=\n  match ext with"
        if text.count(needle) != 1:
            raise ValueError("review the upstream extension ranking")
        text = text.replace(needle, needle + "\n  | .Ext_U => 1\n  | .Ext_Ziccamoc => 3")
    if name == "Vmem.lean":
        # The specialized G-stage walk delegates to a different function.
        # Only its nonrecursive specialization has this exact binder tuple.
        clause = """termination_by (let (_, _, _, _, _, _, level, _) :=
  (sv_width, vpn, access, mxr, do_sum, pt_base, level, ext_ptw)
level).toNat
"""
        if text.count(clause) != 1:
            raise ValueError("review the upstream page walk specialization")
        text = text.replace(clause, "")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    src = args.generated
    files = [src / "LeanRV64D.lean", *sorted((src / "LeanRV64D").glob("*.lean"))]
    if not (src / "LeanRV64D/SpecializationArchSem.lean").is_file():
        parser.error("expected an ArchSem V2 model")
    outputs = {
        OUTPUT / f.relative_to(src): adjust(f.name, f.read_text(encoding="utf8"))
        for f in files
    }
    outputs[OUTPUT / "LeanRV64D/PlatformHooks.lean"] = (MODEL / "PlatformHooks.lean").read_text(encoding="utf8")
    obsolete = set((OUTPUT / "LeanRV64D").glob("*.lean")) - outputs.keys()
    if obsolete:
        parser.error("review obsolete modules before replacing the model: " +
                     ", ".join(sorted(p.name for p in obsolete)))
    changed = []
    for dest, code in outputs.items():
        if dest.is_file() and dest.read_text(encoding="utf8") == code:
            continue
        changed.append(dest.name)
        if not args.check:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(code.encode("utf8"))
    if changed and args.check:
        raise SystemExit("Generated files differ: " + ", ".join(changed))
    print(f"{len(outputs)} modules checked, {len(changed)} updated")


if __name__ == "__main__":
    main()
