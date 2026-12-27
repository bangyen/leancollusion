/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion
import Mathlib.Tactic

/-!
# Cartels that some firms do not join

Theorems 28 and 29 for a market of six firms, where all but the last form a cartel, and for one of
four firms.

## Definitions

* `firstFive`: the first five of six firms.
-/

@[expose] public section

namespace LeancollusionExamples

open Leancollusion MathEconLib.Competition.Cournot

/-- The first five of six firms. -/
def firstFive : Finset (Fin 6) := {0, 1, 2, 3, 4}

/-- Theorem 28: with one firm outside, the screen reads `8 / 15` although five firms collude. -/
example (q : Fin 6 → {q : ℝ // 0 ≤ q}) (hq : IsCartelEquilibrium 6 100 1 10 firstFive q) :
    markupScreen (100 - 1 * ∑ i, (q i).val) (100 - 1 * nashTotalQuantity 6 100 1 10)
      (100 - 1 * monopolyQuantity 100 1 10) = 8 / 15 := by
  rw [cartelEquilibrium_screen (o := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) hq, show firstFive.card = 5 from rfl]
  norm_num [cartelScreen]

/-- Theorem 28: the five members earn more than at the Nash equilibrium. -/
example (q : Fin 6 → {q : ℝ // 0 ≤ q}) (hq : IsCartelEquilibrium 6 100 1 10 firstFive q) :
    (firstFive.card : ℝ) * nashProfit 6 100 1 10 <
      ∑ i ∈ firstFive, (game 6 100 1 10).payoff i q :=
  (cartel_gains_iff (o := 1) (by norm_num) (by norm_num) (by decide) (by decide) hq).2 (by decide)

/-- Theorem 28: three firms out of four gain nothing by forming a cartel. -/
example (q : Fin 4 → {q : ℝ // 0 ≤ q}) (hq : IsCartelEquilibrium 4 100 1 10 {0, 1, 2} q) :
    ¬ ((({0, 1, 2} : Finset (Fin 4)).card : ℝ) * nashProfit 4 100 1 10 <
      ∑ i ∈ {0, 1, 2}, (game 4 100 1 10).payoff i q) := by
  rw [cartel_gains_iff (o := 1) (by norm_num) (by norm_num) (by decide) (by decide) hq]
  decide

/-- Theorem 29: under grim trigger the five members keep to the cartel iff `δ ≥ 49 / 54`. All six
firms together would only need `49 / 73`. -/
example (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect (game 6 100 1 10) δ
        (grimTrigger (cartelProfile firstFive 1 100 1 10 (by norm_num) (by norm_num))
          (symmetricProfile 6 100 1 10 (by norm_num) (by norm_num))) ↔ 49 / 54 ≤ δ := by
  rw [partialCartel_isSubgamePerfect_iff (by norm_num) (by norm_num) (by decide) (by decide) hδ0
    hδ1, show firstFive.card = 5 from rfl]
  norm_num [cartelDiscount]

/-- Theorem 4: the threshold when all six firms collude. -/
example : criticalDiscount 6 = 49 / 73 := by norm_num [criticalDiscount]

end LeancollusionExamples
