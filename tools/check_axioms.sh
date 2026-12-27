#!/usr/bin/env bash
# Fail if any declaration of this project depends on sorryAx or on any axiom outside
# Lean's standard three: propext, Classical.choice, Quot.sound.
#
# Usage: ./tools/check_axioms.sh
# Requires: `lake build` to have run first (uses the built olean files).
set -euo pipefail

cd "$(dirname "$0")/.."
lake env lean tools/CheckAxioms.lean
