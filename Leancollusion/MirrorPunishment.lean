/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.OptimalPunishment

/-!
# The mirror punishment

A one-period punishment where every firm produces the same quantity `x`, followed by a return to
collusion. Three squares decide whether it works. The gain from cheating on collusion grows with the
square of the distance from the collusive quantity to the Nash quantity, the gain from cheating on
the punishment with the square of the distance from `x` to the Nash quantity, and the threat with
the square of the distance from `x` to the collusive quantity.

Taking `x` to be the mirror image of the collusive quantity around the Nash quantity makes the two
gains equal, and sustains the monopoly output whenever `(n + 1) ^ 2 / (16 * n) ≤ δ`.

The punishment has the stick-and-carrot form of Abreu (1986). The quantity and the threshold are
worked out here for the linear Cournot game.

## Definitions

* `stickDiscount`: the threshold.
* `mirrorQuantity`: the mirror image of the collusive quantity around the Nash quantity.

## Theorems

* `collusion_gain`: the gain from cheating on collusion, as a square.
* `punishment_gain`: the gain from cheating on the punishment, as a square.
* `punishment_loss`: what the punishment costs each firm, as a square.
* `stickDiscount_le_iff`: the threshold without division.
* `mirror_isSubgamePerfect`: the mirror punishment works from the threshold up.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191–225. [DOI: 10.1016/0022-0531(86)90025-6](https://doi.org/10.1016/0022-0531(86)90025-6).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- The lowest discount factor at which a one-period punishment sustains the monopoly output, for
two to five firms. -/
noncomputable def stickDiscount (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 / (16 * n)

/-- The mirror image of the collusive quantity around the Nash quantity. -/
noncomputable def mirrorQuantity (n : ℕ) (a b k : ℝ) : ℝ :=
  2 * symmetricQuantity n a b k - collusiveQuantity n a b k

/-- What a firm gains in one period by cheating on collusion. -/
theorem collusion_gain (hb : 0 < b) (hn : 0 < n) :
    deviationProfit n a b k - collusiveProfit n a b k =
      b * (((n : ℝ) + 1) / 2) ^ 2 *
        (symmetricQuantity n a b k - collusiveQuantity n a b k) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold deviationProfit collusiveProfit symmetricQuantity collusiveQuantity monopolyQuantity
  field_simp
  ring

/-- What a firm gains in one period by cheating when everyone should produce `x`. -/
theorem punishment_gain (hb : 0 < b) (x : ℝ) :
    b * bestReply n a b k x ^ 2 - x * (a - b * (n * x) - k) =
      b * (((n : ℝ) + 1) / 2) ^ 2 * (x - symmetricQuantity n a b k) ^ 2 := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold bestReply symmetricQuantity
  field_simp
  ring

/-- What each firm loses in one period when everyone produces `x` and not the collusive quantity. -/
theorem punishment_loss (hb : 0 < b) (hn : 0 < n) (x : ℝ) :
    collusiveProfit n a b k - x * (a - b * (n * x) - k) =
      n * b * (x - collusiveQuantity n a b k) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold collusiveProfit collusiveQuantity monopolyQuantity
  field_simp
  ring

/-- The threshold without division. -/
theorem stickDiscount_le_iff (hn : 0 < n) :
    stickDiscount n ≤ δ ↔ (((n : ℝ) + 1) / 2) ^ 2 ≤ 4 * (δ * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stickDiscount, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The mirror punishment sustains the monopoly output at any `δ` from the threshold up. -/
theorem mirror_isSubgamePerfect (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1)
    (hδ : stickDiscount n ≤ δ) (x : {q : ℝ // 0 ≤ q}) (hx : x.val = mirrorQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
      (stickAndCarrot (collusiveProfile n a b k hb hk.le) (uniformProfile n x)) := by
  have hn0 : 0 < n := by omega
  have hδ0 : 0 ≤ δ := by
    refine le_trans ?_ hδ
    unfold stickDiscount
    positivity
  set d := symmetricQuantity n a b k - collusiveQuantity n a b k with hd
  have hgain := collusion_gain (a := a) (k := k) hb hn0
  have hpun := punishment_gain (n := n) (a := a) (k := k) hb x.val
  have hloss := punishment_loss (a := a) (k := k) hb hn0 x.val
  rw [show x.val - symmetricQuantity n a b k = d by rw [hx, mirrorQuantity, hd]; ring] at hpun
  rw [show x.val - collusiveQuantity n a b k = 2 * d by rw [hx, mirrorQuantity, hd]; ring] at hloss
  have hkey : b * (((n : ℝ) + 1) / 2) ^ 2 * d ^ 2 ≤ δ * (n * b * (2 * d) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right ((stickDiscount_le_iff hn0).1 hδ)
      (mul_nonneg hb.le (sq_nonneg d))
    linarith
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  refine stickAndCarrot_isSubgamePerfect _ hδ0 hδ1 (fun i y => ?_) (fun i y => ?_)
  · rw [stickValue, collusiveProfit_eq, uniform_payoff]
    have hle := deviation_le hb hk.le i y
    rw [← hgain, ← hloss] at hkey
    linarith [mul_le_mul_of_nonneg_left hle hδ', mul_le_mul_of_nonneg_left hkey hδ']
  · rw [stickValue, collusiveProfit_eq, uniform_payoff]
    have hle := uniform_deviation_le (a := a) (k := k) hb x y i
    rw [← hpun, ← hloss] at hkey
    linarith [mul_le_mul_of_nonneg_left hle hδ', mul_le_mul_of_nonneg_left hkey hδ']

end Leancollusion
