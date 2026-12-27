/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import Leancollusion.RepeatedCollusion

/-!
# Numeric checks

The closed forms at the parameters that the simulations use, `a = 100`, `b = 1`, `c = 10`, and the
textbook threshold for two firms. These are proved, so the build fails if a formula changes.
-/

namespace Leancollusion

/-- For two firms the critical discount factor is the textbook `9 / 17`. -/
example : criticalDiscount 2 = 9 / 17 := by norm_num [criticalDiscount]

example : criticalDiscount 3 = 4 / 7 := by norm_num [criticalDiscount]

example : nashQuantity 2 100 1 10 = 30 := by norm_num [nashQuantity]

example : collusionQuantity 2 100 1 10 = 45 / 2 := by norm_num [collusionQuantity]

example : nashProfit 2 100 1 10 = 900 := by norm_num [nashProfit]

example : collusionProfit 2 100 1 10 = 2025 / 2 := by norm_num [collusionProfit]

example : deviationProfit 2 100 1 10 = 18225 / 16 := by norm_num [deviationProfit]

/-- Two firms can meet the constraint at `δ = 3 / 5` but not at `δ = 1 / 2`. -/
example : grimTriggerCalibrated 2 100 1 10 (by norm_num) (by norm_num) (by norm_num) (3 / 5) := by
  rw [grimTrigger_sustainability _ _ _ _ _ _ _ le_rfl _ (by norm_num)]
  norm_num [criticalDiscount]

example : ¬ grimTriggerCalibrated 2 100 1 10 (by norm_num) (by norm_num) (by norm_num) (1 / 2) := by
  rw [grimTrigger_sustainability _ _ _ _ _ _ _ le_rfl _ (by norm_num)]
  norm_num [criticalDiscount]

end Leancollusion
