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

Theorems 28 to 30 for a market of six firms, where all but the last form a cartel, and for one of
four firms. Theorem 32 for three firms.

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
        (grimTrigger (agreementProfile firstFive 1 100 1 10
            (cartelShare 5 1 100 1 10 (by norm_num) (by norm_num)))
          (symmetricProfile 6 100 1 10 (by norm_num) (by norm_num))) ↔ 49 / 54 ≤ δ := by
  refine (cartel_isSubgamePerfect_iff (C := firstFive) (by norm_num) (by norm_num) (by decide)
    (by decide) hδ0 hδ1).trans ?_
  rw [show firstFive.card = 5 from rfl]
  norm_num [cartelDiscount]

/-- Theorem 30: three firms out of four can sustain some agreement, however impatient they are,
although the cartel in Theorem 28 would not pay. -/
example (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : ∃ x : {q : ℝ // 0 ≤ q},
    x.val < symmetricQuantity 4 100 1 10 ∧ IsSubgamePerfect (game 4 100 1 10) δ
      (grimTrigger (agreementProfile {0, 1, 2} 1 100 1 10 x)
        (symmetricProfile 4 100 1 10 (by norm_num) (by norm_num))) :=
  (exists_agreement_iff (by norm_num) (by norm_num) (by decide) (by decide) hδ0 hδ1).2 (by decide)

/-- Theorem 30: with `δ = 9 / 10`, five firms out of six can bring the screen to `216 / 409`. It
always reads less than `3 / 5`. -/
example : maxCartelScreen 5 1 (9 / 10) = 216 / 409 ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1 → maxCartelScreen 5 1 δ < 3 / 5 := by
  refine ⟨by norm_num [maxCartelScreen], fun δ hδ0 hδ1 => ?_⟩
  refine (maxCartelScreen_lt (by norm_num) hδ0 hδ1).trans_eq ?_
  norm_num

/-- Theorem 4: the threshold when all six firms collude. -/
example : criticalDiscount 6 = 49 / 73 := by norm_num [criticalDiscount]

/-- Theorem 32: if three firms share the monopoly output equally, each would earn more by leaving
the other two to collude without it. -/
example (q r : Fin 3 → {q : ℝ // 0 ≤ q})
    (hq : IsCartelEquilibrium 3 100 1 10 Finset.univ q) (hshare : (q 0).val = 15)
    (hr : IsCartelEquilibrium 3 100 1 10 (Finset.univ.erase 0) r) :
    (game 3 100 1 10).payoff 0 q < (game 3 100 1 10).payoff 0 r := by
  refine (leaving_pays_iff (o := 0) (by norm_num) (by norm_num) (by decide) (by decide)
    (Finset.mem_univ 0) hq ?_ hr).2 (by norm_num)
  rw [hshare, Finset.card_univ, Fintype.card_fin]
  norm_num [cartelQuantity, symmetricQuantity]

end LeancollusionExamples
