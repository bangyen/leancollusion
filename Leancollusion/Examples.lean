/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Leancollusion.CournotNash
import Leancollusion.FiveFirms
import Leancollusion.ScreenCapAttained
import Leancollusion.TargetedDuopoly
import Mathlib.Tactic

/-!
# Numeric checks

The closed forms at the parameters that the simulations use, `a = 100`, `b = 1`, `k = 10`, and the
textbook threshold for two firms. These are proved, so the build fails if a formula changes.
-/

namespace Leancollusion

open MathEconLib.Competition.Cournot

/-- For two firms the critical discount factor is the textbook `9 / 17`. -/
example : criticalDiscount 2 = 9 / 17 := by norm_num [criticalDiscount]

example : criticalDiscount 3 = 4 / 7 := by norm_num [criticalDiscount]

example : symmetricQuantity 2 100 1 10 = 30 := by norm_num [symmetricQuantity]

example : collusiveQuantity 2 100 1 10 = 45 / 2 := by
  norm_num [collusiveQuantity, monopolyQuantity]

example : nashProfit 2 100 1 10 = 900 := by norm_num [nashProfit]

example : collusiveProfit 2 100 1 10 = 2025 / 2 := by norm_num [collusiveProfit]

example : deviationProfit 2 100 1 10 = 18225 / 16 := by norm_num [deviationProfit]

/-- An asymmetric split of the Nash output is not an equilibrium. -/
example : ¬ (game 2 100 1 10).IsNash ![⟨20, by norm_num⟩, ⟨40, by norm_num⟩] := by
  rw [cournotNash_iff (by norm_num) (by norm_num)]
  intro h
  have := congrArg Subtype.val (congrFun h 0)
  norm_num [symmetricProfile, symmetricQuantity] at this

/-- Two firms can meet the constraint at `δ = 3 / 5` but not at `δ = 1 / 2`. -/
example : GrimTriggerConstraint 2 100 1 10 (by norm_num) (by norm_num) (3 / 5) := by
  rw [grimTrigger_sustainability (by norm_num) (by norm_num) le_rfl (by norm_num)]
  norm_num [criticalDiscount]

example : ¬ GrimTriggerConstraint 2 100 1 10 (by norm_num) (by norm_num) (1 / 2) := by
  rw [grimTrigger_sustainability (by norm_num) (by norm_num) le_rfl (by norm_num)]
  norm_num [criticalDiscount]

/-- So grim trigger is a subgame-perfect equilibrium of the repeated duopoly at `δ = 3 / 5`. -/
example : IsSubgamePerfect (game 2 100 1 10) (3 / 5) (grimTrigger
    (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num))
    (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) := by
  rw [collusion_isSubgamePerfect_iff (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num)]
  norm_num [criticalDiscount]

/-- At `δ = 1 / 2` it is not. -/
example : ¬ IsSubgamePerfect (game 2 100 1 10) (1 / 2) (grimTrigger
    (collusiveProfile 2 100 1 10 (by norm_num) (by norm_num))
    (symmetricProfile 2 100 1 10 (by norm_num) (by norm_num))) := by
  rw [collusion_isSubgamePerfect_iff (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num)]
  norm_num [criticalDiscount]

/-- At `δ = 1 / 2` two firms can still cut output from 30 each to about 22.9, where the monopoly
share is 22.5. -/
example : leastQuantity 2 100 1 10 (1 / 2) = 390 / 17 := by norm_num [leastQuantity]

/-- The markup screen can then read up to `16 / 17`, just short of the monopoly reading. -/
example : maxScreen 2 (1 / 2) = 16 / 17 := by norm_num [maxScreen]

/-- Ten firms at the same `δ` can only reach `80 / 161`, about half way. -/
example : maxScreen 10 (1 / 2) = 80 / 161 := by norm_num [maxScreen]

/-- With ten firms, the best punishment needs `δ` of only `81 / 121`, about 0.67. -/
example : leastDiscount 10 = 81 / 121 := by norm_num [leastDiscount]

/-- Grim trigger needs `121 / 161`, about 0.75. -/
example : criticalDiscount 10 = 121 / 161 := by norm_num [criticalDiscount]

/-- With two firms, a one-period punishment needs `δ` of only `9 / 32`, against `9 / 17`. -/
example : stickDiscount 2 = 9 / 32 := by norm_num [stickDiscount]

/-- That punishment is for each firm to produce 37.5, against 30 at Nash and 22.5 in collusion. -/
example : mirrorQuantity 2 100 1 10 = 75 / 2 := by
  norm_num [mirrorQuantity, symmetricQuantity, collusiveQuantity, monopolyQuantity]

/-- At `δ = 1 / 5`, two firms can collude fully by punishing only the cheater. -/
example : IsSubgamePerfect (game 2 100 1 10) (1 / 5)
    (simpleStrategy (targetedPath 100 1 10 (by norm_num) (by norm_num))) :=
  targeted_isSubgamePerfect _ _ (by norm_num) (by norm_num)

/-- The cheater then produces 7.5 for one period, and the other firm 52.5. -/
example : (cheaterQuantity 100 1 10 (by norm_num) (by norm_num)).val = 15 / 2 ∧
    (punisherQuantity 100 1 10 (by norm_num) (by norm_num)).val = 105 / 2 := by
  norm_num [cheaterQuantity, punisherQuantity, scaled]

/-- With five firms the limit is `4 / 9`, just below the `9 / 20` that symmetric strategies need. -/
example : leastDiscount 5 = 4 / 9 ∧ stickDiscount 5 = 9 / 20 := by
  norm_num [leastDiscount, stickDiscount]

/-- For ten firms at `δ = 4 / 9`, no strategies let the screen read above `16 / 27`. -/
example : screenCap 10 (4 / 9) = 16 / 27 := by
  have h : √(4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [screenCap, h]
  norm_num

/-- Under grim trigger it reads at most `64 / 153`. -/
example : maxScreen 10 (4 / 9) = 64 / 153 := by norm_num [maxScreen]

end Leancollusion
