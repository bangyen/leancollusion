/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion

/-!
# The market of the regulator simulations

Theorems 39 to 43, 45 and 46 for two firms and `a = 100`. The default cost there is 10.

## Theorems

* `default_isNash`: at the default cost, the Nash price is 40.
-/

@[expose] public section

namespace LeancollusionExamples

open Leancollusion MathEconLib.GameTheory

/-- Theorem 39: at the default cost, the Nash price is 40. -/
theorem default_isNash : (powerGame 2 100 10).IsNash (samePrice 2 ⟨40, by norm_num⟩) :=
  (samePrice_isNash_iff two_pos (by norm_num) _ (by norm_num) (by norm_num)).2
    (by norm_num [priceGap])

/-- Theorem 39: in every equilibrium in which somebody buys, both firms charge 40. -/
example (p : Fin 2 → {p : ℝ // 0 < p}) (hdem : ∑ j, (p j).val < 200)
    (hp : (powerGame 2 100 10).IsNash p) : p = samePrice 2 ⟨40, by norm_num⟩ := by
  have h40 := default_isNash
  rw [← intensityGame_two] at hp h40
  refine (existsUnique_intensity_isNash two_pos (by norm_num) two_pos.le (by norm_num)).unique
    ⟨by push_cast; linarith, hp⟩ ⟨?_, h40⟩
  norm_num [samePrice]

/-- Theorem 40: in the simulations' market with a cost of 40, two competing firms charge more than
the best common price of 70. -/
example (P : {p : ℝ // 0 < p}) (h40 : 40 < P.val) (h100 : P.val < 100)
    (hP : (powerGame 2 100 40).IsNash (samePrice 2 P)) : 70 < P.val := by
  have h := priceGap_pos_iff two_pos (by norm_num) h40 h100
    ((samePrice_isNash_iff two_pos (by norm_num) P h40 h100).1 hP) (x := 70)
      (by norm_num) (by norm_num)
  exact h.1 (by norm_num [priceGap])

/-- Theorem 40: with the power `4 / 5`, any common Nash price is at least the best common price of
55, even at the default cost. -/
example (P : {p : ℝ // 0 < p}) (h10 : 10 < P.val) (h100 : P.val < 100)
    (hP : (intensityGame 2 (4 / 5) 100 10).IsNash (samePrice 2 P)) : 55 ≤ P.val := by
  have := best_le_nash_of_intensity_le_one le_rfl (by norm_num) (by norm_num)
    (by norm_num) P h10 h100 hP
  linarith

/-- Theorem 41: firms that value the next period at one quarter can sustain the best common price of
55 by the threat of returning to 40. -/
example : IsSubgamePerfect (powerGame 2 100 10) (1 / 4)
    (grimTrigger (samePrice 2 ⟨55, by norm_num⟩) (samePrice 2 ⟨40, by norm_num⟩)) :=
  (power_grimTrigger_isSubgamePerfect_iff two_pos (by norm_num) (by norm_num) (by norm_num) _ _
    (by norm_num) (by norm_num) (by norm_num) default_isNash (by norm_num [marketGain])).2
      (by norm_num [departureCap, marketGain])

/-- Theorem 41: at `6 / 25` this threat is not enough. -/
example : ¬ IsSubgamePerfect (powerGame 2 100 10) (6 / 25)
    (grimTrigger (samePrice 2 ⟨55, by norm_num⟩) (samePrice 2 ⟨40, by norm_num⟩)) := by
  rw [power_grimTrigger_isSubgamePerfect_iff two_pos (by norm_num) (by norm_num) (by norm_num) _ _
    (by norm_num) (by norm_num) (by norm_num) default_isNash (by norm_num [marketGain])]
  norm_num [departureCap, marketGain]

/-- Theorem 42: at `3 / 100` no strategies at all sustain the price of 55. -/
example : ¬ IsSustainable (powerGame 2 100 10) (3 / 100) (samePrice 2 ⟨55, by norm_num⟩) := by
  intro h
  have := departureCap_of_isSustainable two_pos (by norm_num) (by norm_num) (by norm_num) _
    (by norm_num) (by norm_num) h
  norm_num [departureCap, marketGain] at this

/-- Theorem 45: at `7 / 200` some strategies sustain the price of 55, if firms may price above
100. -/
example : IsSustainable (powerGame 2 100 10) (7 / 200) (samePrice 2 ⟨55, by norm_num⟩) :=
  (power_isSustainable_iff le_rfl (by norm_num) (by norm_num) (by norm_num) _
    (by norm_num) (by norm_num)).2 (by norm_num [departureCap, marketGain])

/-- Theorem 46: at `39 / 500` one period at a price of 24.5 after any departure sustains the price
of 55. No price above 100 is needed. -/
example : IsSustainable (powerGame 2 100 10) (39 / 500) (samePrice 2 ⟨55, by norm_num⟩) :=
  power_priceWar_isSustainable two_pos (by norm_num) (by norm_num) (by norm_num) _
    ⟨49 / 2, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num [warValue, marketGain]) (by norm_num [warValue, marketGain])
    (by norm_num [warValue, marketGain]) (by norm_num [warValue, marketGain])

/-- Theorem 43: at the default settings, if one firm's quality is twice the other's, the average
price of competing firms is still at least 40. -/
example (p : Fin 2 → {p : ℝ // 0 < p}) (hdem : ∑ j, (p j).val < (2 : ℕ) * 100)
    (hp : (qualityGame 2 ![1, 2] 2 100 10).IsNash p) : 40 ≤ (∑ j, (p j).val) / (2 : ℕ) :=
  nash_le_average two_pos (by norm_num) two_pos.le (fun i => by fin_cases i <;> norm_num) hdem hp
    ⟨40, by norm_num⟩ (by norm_num) (by norm_num) (intensityGame_two ▸ default_isNash)

end LeancollusionExamples
