/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import Lean.Util.CollectAxioms
import Leancollusion
import LeancollusionExamples

/-!
# Axiom check

Fails if any declaration of this project, public or private, depends on axioms other than Lean's
standard three. `tools/check_axioms.sh` runs it.
-/

open Lean

run_cmd do
  let env ← getEnv
  let roots := [`Leancollusion, `LeancollusionExamples]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array MessageData := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    if roots.contains mod.getRoot then
      count := count + 1
      let extra := (← collectAxioms name).toList.filter (!allowed.contains ·)
      unless extra.isEmpty do
        bad := bad.push m!"{name}: {extra}"
  if count < 500 then
    throwError "only {count} declarations found, so something was not loaded"
  unless bad.isEmpty do
    throwError "unexpected axioms: {bad.toList}"
  logInfo m!"OK: all {count} declarations depend only on the standard axioms."
