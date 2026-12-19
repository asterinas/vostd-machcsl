#!/usr/bin/env bash
# Regenerate the ArchSem model. Run under Linux or WSL with an OCaml 4.14+
# opam switch, dune, the Sail build dependencies, z3 and Python 3.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cache=${SAIL_CACHE:-"${XDG_CACHE_HOME:-$HOME/.cache}/vostd-machcsl"}
mkdir -p "$cache"
cache=$(cd "$cache" && pwd)
compiler=e2275f8877e82c6d9ca1039d8ee1559603ea80a7
model=63268e3e764eba0fb5b2ae508a1ef15f25d35b33
work=$(mktemp -d "$cache/gen.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

fetch() {
    local repository=$1 revision=$2 digest=$3
    local archive="$cache/$revision.tar.gz"
    if [[ ! -f "$archive" ]]; then
        curl -fLsS --retry 3 "https://codeload.github.com/$repository/tar.gz/$revision" -o "$work/source.tar.gz"
        mv "$work/source.tar.gz" "$archive"
    fi
    echo "$digest  $archive" | sha256sum -c -
    mkdir "$work/$revision"
    tar xzf "$archive" --strip-components=1 -C "$work/$revision"
}

fetch rems-project/sail "$compiler" 0feca14138a1e3eb69b638e3a848463f771b21af373e6f4eb7f239cbb4f5c32d
fetch riscv/sail-riscv "$model" c483d477812ed66743a203e52149c027ad28008edfcc8d46db6c89389247d66d
patch --batch --fuzz=0 --forward -p1 -d "$work/$model" < "$root/tools/patches/sail-riscv/atomic-pte-update.patch"
(
    cd "$work/$compiler"
    dune build --release -j "${SAIL_JOBS:-8}" --only-packages libsail,sail_maker,sail,sail_lean_backend @install
    dune install --release --prefix "$work/inst" libsail sail_maker sail sail_lean_backend
)
export PATH="$work/inst/bin:$PATH"
command -v z3
sail --version
cd "$work/$model/model"
mapfile -t modules < <(sed 's/#.*//' "$root/model/sail-modules.txt" | tr -s '[:space:]' '\n' | sed '/^$/d')
mkdir "$work/out"
sail --strict-var --strict-bitvector --strict-exponentials \
    --require-version 0.20.3 --memo-z3 --memo-z3-path "$cache/$compiler-$model.smt" \
    --config "$root/model/sail-config-rv64d.json" \
    --lean --lean-output-dir "$work/out" --lean-force-output \
    --lean-non-beq-type instruction --lean-non-beq-type instr_info --lean-non-beq-type HartState \
    --lean-non-beq-type ExecutionResult --lean-non-beq-type Step --lean-noncomputable \
    --lean-noncomputable-function encdec_forwards --lean-noncomputable-function encdec_backwards \
    --lean-noncomputable-function encdec_forwards_matches --lean-noncomputable-function encdec_backwards_matches \
    --lean-noncomputable-function encdec_compressed_forwards --lean-noncomputable-function encdec_compressed_backwards \
    --lean-noncomputable-function encdec_compressed_forwards_matches --lean-noncomputable-function encdec_compressed_backwards_matches \
    --lean-import-file ../handwritten_support/RiscvExtras.lean \
    -o Lean_RV64D "${modules[@]}" riscv.sail_project
python3 "$root/tools/install_model.py" "$work/out/Lean_RV64D" "$@"
