#!/usr/bin/env sh
# Build the formalization. Requires elan (https://github.com/leanprover/elan).
set -e
cd "$(dirname "$0")"
# Use the same Lean toolchain as current Mathlib.
curl -sSfL https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
lake update
lake exe cache get
lake build
