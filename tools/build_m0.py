#!/usr/bin/env python3
"""Build the RV64 M0 client with OSDK from a separate Asterinas checkout."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/m0"
CLIENT = ROOT / "kernels/m0"
TARGET = "riscv64imac-unknown-none-elf"


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def update(path, content):
    if not path.is_file() or path.read_bytes() != content:
        path.write_bytes(content)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--asterinas", help="path to the local Asterinas repository")
    parser.add_argument("--verify", action="store_true", help="check the freshly linked ELF with Lean")
    args = parser.parse_args()
    local = ROOT / ".asterinas-path"
    src = args.asterinas or os.getenv("ASTERINAS_DIR")
    if not src and local.is_file():
        src = local.read_text(encoding="utf-8-sig").strip()
    if not src:
        parser.error("Set ASTERINAS_DIR or put the checkout path in .asterinas-path")
    if os.name == "nt":
        # Build on Linux. Keep Lake and the Lean package cache on the host.
        subprocess.run(["wsl.exe", "-e", "python3", "tools/build_m0.py",
                        "--asterinas", src], cwd=ROOT, check=True)
    else:
        build_linux(src)
    if args.verify:
        verify_m0()


def verify_m0():
    """Let Lake build and refresh the proof imports for the selected artifacts."""
    if "M0_ARGS_DTB" in os.environ or (OUT / "virt.dtb").is_file():
        command = ["lake", "lean", "tools/verify_m0.lean"]
    else:
        print("No DTB supplied. Checking the ELF only, with DTB obligations conditional.", flush=True)
        command = ["lake", "build", "+Verification.M0.Artifact"]
    subprocess.run(command, cwd=ROOT, check=True)


def build_linux(src):
    import tomllib

    if re.match(r"^[a-zA-Z]:[\\/]", src):
        src = output("wslpath", "-u", src.replace("\\", "/"))
    a = Path(src).expanduser().resolve()
    if not all((a / p).is_file() for p in
               ["ostd/Cargo.toml", "osdk/Cargo.toml", "rust-toolchain.toml"]):
        raise SystemExit(f"Missing OSTD, OSDK or toolchain in {a}")
    git = ["git", "-C", a]
    revision = output(*git, "rev-parse", "HEAD")
    channel = tomllib.loads((a / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    work = OUT / "kernel"
    (work / "src").mkdir(parents=True, exist_ok=True)
    manifest = (CLIENT / "Cargo.toml.in").read_text().replace(
        "@OSTD@", json.dumps(str(a / "ostd"), ensure_ascii=False))
    update(work / "Cargo.toml", manifest.encode())
    update(work / "rust-toolchain.toml", f'[toolchain]\nchannel = "{channel}"\n'.encode())
    for p in ["OSDK.toml", "src/lib.rs"]:
        update(work / p, (CLIENT / p).read_bytes())

    host = OUT / "osdk"
    os.environ["PATH"] = f"{host}/debug:{Path.home()}/.cargo/bin:" + os.environ["PATH"]
    os.environ.update(RUSTUP_TOOLCHAIN=channel, OSDK_LOCAL_DEV="1")
    for key in ["CARGO_TARGET_DIR", "CARGO_BUILD_TARGET", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"]:
        os.environ.pop(key, None)
    print(f"Building M0 from {a} at {revision} with {channel}", flush=True)
    subprocess.run(["cargo", "build", "--locked", "--manifest-path", a / "osdk/Cargo.toml",
                    "--target-dir", host, "-j", "8"], check=True, cwd=ROOT)
    build = ["cargo", "osdk", "build", "--release", "--target-arch", "riscv64"]
    subprocess.run(build, cwd=work, check=True)
    elf = work / "target" / TARGET / "release/m0-osdk-bin"
    base = work / "target/osdk/m0-run-base"
    deps = tomllib.loads((base / "Cargo.toml").read_text())["dependencies"]
    if Path(deps["ostd"]["path"]).resolve() != a / "ostd":
        raise RuntimeError("The generated OSDK binary does not link the requested OSTD")
    data = elf.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    symbols = {}
    wanted = {"_start", "riscv_boot", "__ostd_main", "__kernel_end", "__kernel_loaded_offset"}
    for line in output("readelf", "-sW", elf).splitlines():
        fields = line.split()
        if len(fields) >= 8 and fields[7] in wanted:
            symbols[fields[7]] = hex(int(fields[1], 16))
    if symbols.get("_start") != hex(int.from_bytes(data[24:32], "little")):
        raise RuntimeError("ELF entry does not match _start")
    report = {
        "asterinas": str(a), "revision": revision,
        "changes": output(*git, "status", "--short", "--", "ostd", "osdk", "Cargo.toml", "Cargo.lock"),
        "toolchain": channel, "rustc": output("rustc", "-Vv"),
        "osdk": output("cargo", "osdk", "--version"), "command": build, "target": TARGET,
        "features": "OSTD defaults", "sha256": digest, "symbols": symbols,
        "inputs": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in [work / "Cargo.toml", work / "src/lib.rs", work / "OSDK.toml",
                             base / "Cargo.lock", base / "riscv64.ld"]},
    }
    (OUT / "m0.elf").write_bytes(data)
    (OUT / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{OUT / 'm0.elf'}  SHA-256 {digest}")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as err:
        sys.exit(err.returncode)
