/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion

/-!
# An authority that looks for cartels

Theorems 31 and 34 for two firms with `δ = 9 / 10` that are found with probability `1 / 5` in each
period. Each earns 900 per period at the
Nash equilibrium and 1012.5 by colluding.
-/

@[expose] public section

namespace LeancollusionExamples

open Leancollusion MathEconLib.Competition.Cournot

/-- Theorem 31: without fines, they still collude. -/
example (i : Fin 2) :
    IsBestPlan (9 / 10) (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 0 i)
      (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) :=
  (enforcedPayoff_isBestPlan_iff_of_no_fine (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) i).2 (by norm_num [criticalDiscount])

/-- Theorem 31: a fine of 500 for each firm deters them. -/
example (i : Fin 2) :
    ¬ IsBestPlan (9 / 10) (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 500 i)
        (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) := by
  rw [enforcedPayoff_isBestPlan_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [criticalDiscount, deviationProfit, nashProfit]

/-- Theorem 31: a fine of 562.5 deters them however patient they are. -/
example (i : Fin 2) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsBestPlan δ (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 562.5 i)
        (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) :=
  fine_deters (by norm_num) (by norm_num) le_rfl hδ0 hδ1 (by norm_num) (by norm_num) i
    (by norm_num [collusiveProfit, nashProfit])

/-- Theorem 34: a fine of 250 is not enough without leniency. -/
example (i : Fin 2) :
    IsBestPlan (9 / 10) (enforcedPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 250 i)
      (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) :=
  (enforcedPayoff_isBestPlan_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) i).2
      (by norm_num [criticalDiscount, deviationProfit, nashProfit])

/-- Theorem 34: it is enough if a firm that departs is spared the fine. -/
example (i : Fin 2) :
    ¬ IsBestPlan (9 / 10) (lenientPayoff 2 100 1 10 (by norm_num) (by norm_num) (1 / 5) 250 i)
        (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num) i) := by
  rw [lenientPayoff_isBestPlan_iff (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [criticalDiscount, deviationProfit, nashProfit]

end LeancollusionExamples
