#!/usr/bin/env bash
# One-command local reproduction script for Project Newton M1 (Bounded Payor in TAct).
# Runs: (1) pin verification, (2) Lean 4.33.1 compilation of M1Challenge & M1Solution,
# (3) #print axioms check, (4) M1Check.lean (loadExts := false), and
# (5) optional lean4export + nanoda_bin independent Rust kernel replay.
#
# Usage:
#   ROUTEB_REPO=/path/to/open-source-game-theory \
#   PINS59_FILE=/path/to/pins59.sorted.txt \
#   [LEAN4EXPORT_DIR=/path/to/lean4export-15f6055e] \
#   [NANODA_BIN=/path/to/nanoda_bin] \
#   ./reproduce.sh

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROUTEB_REPO="${ROUTEB_REPO:?Set ROUTEB_REPO to local checkout of ColombanD/open-source-game-theory @ 3f994641}"
ARITH_DIR="$ROUTEB_REPO/arith"
WORKDIR="$(mktemp -d)"
trap 'rm -rf "$WORKDIR"' EXIT

echo "=== 1. Toolchain & Input Checksums ==="
cd "$ARITH_DIR"
lean --version
lake --version
sha256sum lean-toolchain lakefile.toml lake-manifest.json \
  "$SCRIPT_DIR/lean/M1Challenge.lean" \
  "$SCRIPT_DIR/lean/M1Solution.lean" \
  "$SCRIPT_DIR/lean/M1Check.lean"

if [[ -n "${PINS59_FILE:-}" ]]; then
  echo "=== 2. Verify 59-file route-b Closure Pins ==="
  (cd "$ROUTEB_REPO" && sha256sum -c "$PINS59_FILE" | tail -n 5; exit ${PIPESTATUS[0]})
fi

cp "$SCRIPT_DIR/lean/M1Challenge.lean" "$WORKDIR/M1Challenge.lean"
cp "$SCRIPT_DIR/lean/M1Solution.lean" "$WORKDIR/M1Solution.lean"
cp "$SCRIPT_DIR/lean/M1Check.lean" "$WORKDIR/M1Check.lean"

BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"

echo "=== 3. Compile M1Challenge.olean & M1Solution.olean ==="
lake env lean --root="$WORKDIR" -o "$WORKDIR/M1Challenge.olean" "$WORKDIR/M1Challenge.lean"
lake env lean --root="$WORKDIR" -o "$WORKDIR/M1Solution.olean" "$WORKDIR/M1Solution.lean"

echo "=== 4. Verify #print axioms (m1, m1V) ==="
cat <<'LEAN' > "$WORKDIR/CheckAxioms.lean"
import M1Solution
#print axioms ArithS.M1Draft.m1
#print axioms ArithS.M1Draft.m1V
LEAN
LEAN_PATH="$WORKDIR:$BASE_LEAN_PATH" lake env lean "$WORKDIR/CheckAxioms.lean"

echo "=== 5. Run M1Check.lean (loadExts := false) ==="
LEAN_ABORT_ON_PANIC=1 LEAN_PATH="$WORKDIR:$BASE_LEAN_PATH" \
  lake env lean --run "$WORKDIR/M1Check.lean"

if [[ -n "${LEAN4EXPORT_DIR:-}" && -n "${NANODA_BIN:-}" ]]; then
  echo "=== 6. Export NDJSON via lean4export & Replay in nanoda_bin ==="
  mkdir -p "$WORKDIR/export_src"
  cp "$LEAN4EXPORT_DIR/Export.lean" "$LEAN4EXPORT_DIR/Main.lean" "$WORKDIR/export_src/"
  LEAN_PATH="$WORKDIR/export_src:$BASE_LEAN_PATH" \
    lake env lean --root="$WORKDIR/export_src" -o "$WORKDIR/export_src/Export.olean" "$WORKDIR/export_src/Export.lean"
  LEAN_PATH="$WORKDIR:$WORKDIR/export_src:$BASE_LEAN_PATH" \
    lake env lean --run "$WORKDIR/export_src/Main.lean" M1Solution -- ArithS.M1Draft.m1 ArithS.M1Draft.m1V \
    > "$WORKDIR/M1Solution_export.ndjson"
  cat <<JSON > "$WORKDIR/nanoda_config.json"
{
  "export_file_path": "$WORKDIR/M1Solution_export.ndjson",
  "use_stdin": false,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true,
  "print_axioms": true,
  "unsafe_permit_all_axioms": false
}
JSON
  "$NANODA_BIN" "$WORKDIR/nanoda_config.json"
else
  echo "=== 6. Skipped nanoda replay (set LEAN4EXPORT_DIR and NANODA_BIN to run) ==="
fi

echo "=== REPRODUCTION COMPLETE ==="
