/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.HiddenCollusion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Theorem 36: what collusion costs buyers

Buyers gain the area between the demand curve and the price. This file finds how much of it they
lose at a given reading of the markup screen, compared with the Nash equilibrium.

A reading of `s` costs them `s * (4 * n - s * (n - 1)) / (3 * n + 1)` of what full collusion would.
That is more than `s` for readings below 1. They also always lose more than the firms gain, since
some sales no longer happen.

## Definitions

* `buyerSurplus`: the buyers' surplus when total output is `Q`.
* `buyerLoss`: what the buyers lose compared with the Nash equilibrium.

## Theorems

* `buyerSurplus_eq_integral`: this is the area between demand and price.
* `buyerLoss_eq`: the buyers' loss, from the screen reading.
* `buyers_lose_more`: it exceeds the firms' total gain.

## References

* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 1.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k s : ℝ}

/-- The buyers' surplus at total output `Q`, when each further unit lowers the price by `b`. -/
noncomputable def buyerSurplus (b Q : ℝ) : ℝ := b * Q ^ 2 / 2

/-- What buyers lose when total output is `Q` instead of the Nash one. -/
noncomputable def buyerLoss (n : ℕ) (a b k Q : ℝ) : ℝ :=
  buyerSurplus b (nashTotalQuantity n a b k) - buyerSurplus b Q

/-- The surplus is the area between the demand curve and the price. -/
theorem buyerSurplus_eq_integral (a b Q : ℝ) :
    buyerSurplus b Q = ∫ x in (0 : ℝ)..Q, ((a - b * x) - (a - b * Q)) := by
  have h : ∀ x : ℝ, (a - b * x) - (a - b * Q) = b * Q - b * x := fun x => by ring
  simp only [h]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, buyerSurplus, smul_eq_mul]
  ring

/-- **Theorem 36:** at a screen reading of `s`, buyers lose this share of what they would lose at
the monopoly price. -/
theorem buyerLoss_eq (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) {Q : ℝ}
    (hs : markupScreen (a - b * Q) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) = s) :
    buyerLoss n a b k Q =
      s * (4 * n - s * (n - 1)) / (3 * n + 1) * buyerLoss n a b k (monopolyQuantity a b k) := by
  rw [output_of_screen hb hk hn hs]
  unfold buyerLoss buyerSurplus nashTotalQuantity symmetricQuantity monopolyQuantity
  field_simp
  ring

/-- When total output is below the Nash one, buyers lose more than the firms gain. -/
theorem buyers_lose_more (hb : 0 < b) (hk : k < a) (q : Fin n → {q : ℝ // 0 ≤ q})
    (hq : ∑ i, (q i).val < nashTotalQuantity n a b k) :
    ∑ i, (game n a b k).payoff i q - n * nashProfit n a b k <
      buyerLoss n a b k (∑ i, (q i).val) := by
  have hprice : b * nashTotalQuantity n a b k < a - k := by
    have h : a - k - b * nashTotalQuantity n a b k = (a - k) / ((n : ℝ) + 1) := by
      unfold nashTotalQuantity symmetricQuantity
      field_simp
      ring
    exact sub_pos.1 (h ▸ div_pos (sub_pos.2 hk) (by positivity))
  rw [sum_payoff, nash_industry_profit hb, buyerLoss, buyerSurplus, buyerSurplus]
  have h1 := mul_pos (sub_pos.2 hq) (sub_pos.2 hprice)
  have h2 := mul_pos hb (mul_pos (sub_pos.2 hq) (sub_pos.2 hq))
  linarith

end Leancollusion
