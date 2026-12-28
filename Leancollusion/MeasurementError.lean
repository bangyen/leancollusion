/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.EveryPeriod
public import Leancollusion.UnequalCosts

/-!
# Theorem 14: the screen when demand and costs are measured with error

The markup screen needs the Nash and monopoly prices, which depend on the demand intercept `a` and
the marginal cost `k`. Suppose that the regulator uses estimates `a'` and `k'` instead. The reading
is then a stretched and shifted copy of the true one, whatever the price. The slope of demand does
not matter.

At the Nash price, an error in costs shifts the reading `n` times as much as one of the same size in
demand. If demand is measured correctly and costs are underestimated, competitive firms look
collusive. The regulator is assumed to know the number of firms and to see the price exactly.

## Definitions

* `estimatedScreen`: the reading at a price, given a demand intercept and a marginal cost.
* `screenShift`: the reading at the true Nash price.

## Theorems

* `estimatedScreen_eq_markupScreen`: with the true values this is the markup screen.
* `estimatedScreen_formula`: the reading as a function of the price.
* `estimatedScreen_eq`: the reading from estimates, in terms of the true one.
* `estimatedScreen_nash`: at the true Nash price it is `screenShift`.
* `unequal_screen_nash`: with unequal costs, the average cost gives the zero of the scale.
* `estimatedScreen_le_every`: the cap of Theorem 12, allowing for the errors.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a a' b k k' p δ : ℝ}

/-- The markup screen at price `p`, for demand intercept `a` and marginal cost `k`. -/
noncomputable def estimatedScreen (n : ℕ) (a k p : ℝ) : ℝ :=
  markupScreen p ((a + n * k) / ((n : ℝ) + 1)) ((a + k) / 2)

/-- What the screen reads for competitive firms, when `a'` and `k'` are used in place of `a` and
`k`. -/
noncomputable def screenShift (n : ℕ) (a a' k k' : ℝ) : ℝ :=
  2 * ((a - a') + n * (k - k')) / (((n : ℝ) - 1) * (a' - k'))

/-- With the true demand and costs, the screen is the one used in the other files. -/
theorem estimatedScreen_eq_markupScreen (hb : 0 < b) :
    estimatedScreen n a k p =
      markupScreen p (a - b * nashTotalQuantity n a b k) (a - b * monopolyQuantity a b k) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hN : a - b * nashTotalQuantity n a b k = (a + n * k) / ((n : ℝ) + 1) := by
    unfold nashTotalQuantity symmetricQuantity
    field_simp
    ring
  have hM : a - b * monopolyQuantity a b k = (a + k) / 2 := by
    unfold monopolyQuantity
    field_simp
    ring
  rw [estimatedScreen, hN, hM]

/-- The reading as a function of the price. -/
theorem estimatedScreen_formula (hn : 2 ≤ n) (hk : k < a) :
    estimatedScreen n a k p =
      2 * (((n : ℝ) + 1) * p - (a + n * k)) / (((n : ℝ) - 1) * (a - k)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hak : a - k ≠ 0 := (sub_pos.mpr hk).ne'
  have hgap : (a + k) / 2 - (a + n * k) / ((n : ℝ) + 1) =
      ((n : ℝ) - 1) * (a - k) / (2 * ((n : ℝ) + 1)) := by
    field_simp
    ring
  rw [estimatedScreen, markupScreen, hgap]
  field_simp

/-- **Theorem 14:** estimates stretch the true reading by `(a - k) / (a' - k')` and shift it by
`screenShift`. -/
theorem estimatedScreen_eq (hn : 2 ≤ n) (hk : k < a) (hk' : k' < a') :
    estimatedScreen n a' k' p =
      (a - k) / (a' - k') * estimatedScreen n a k p + screenShift n a a' k k' := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h1 : a - k ≠ 0 := (sub_pos.mpr hk).ne'
  have h2 : a' - k' ≠ 0 := (sub_pos.mpr hk').ne'
  rw [estimatedScreen_formula hn hk, estimatedScreen_formula hn hk', screenShift]
  field_simp
  ring

/-- Firms that compete at the true Nash price read as `screenShift`, and not as 0. -/
theorem estimatedScreen_nash (hn : 2 ≤ n) (hk : k < a) (hk' : k' < a') :
    estimatedScreen n a' k' ((a + n * k) / ((n : ℝ) + 1)) = screenShift n a a' k k' := by
  rw [estimatedScreen_eq hn hk hk', estimatedScreen, screen_nash_zero, mul_zero, zero_add]

/-- When costs differ and every firm produces, a screen that uses the average cost reads 0 at the
Nash equilibrium. Nothing similar holds for the monopoly end of the scale, since a joint monopoly
would use only the cheapest firm. -/
theorem unequal_screen_nash {c : Fin n → ℝ} (hb : 0 < b) (hn : 0 < n)
    (h0 : ∀ i, 0 ≤ unequalQuantity n a b c i) {q : Fin n → {q : ℝ // 0 ≤ q}}
    (hq : (unequalGame n a b c).IsNash q) :
    estimatedScreen n a (averageCost n c) (a - b * ∑ i, (q i).val) = 0 := by
  rw [(unequal_isNash_iff hb h0 q).1 hq]
  change estimatedScreen n a (averageCost n c) (a - b * ∑ i, unequalQuantity n a b c i) = 0
  rw [estimatedScreen_eq_markupScreen hb, sum_unequalQuantity hb hn, screen_nash_zero]

/-- The cap of Theorem 12, when the screen uses estimates of demand and costs. -/
theorem estimatedScreen_le_every (hb : 0 < b) (hk : k < a) (hk' : k' < a') (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ : δ < leastDiscount n)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) :
    estimatedScreen n a' k' (a - b * totalOutput σ h) ≤
      (a - k) / (a' - k') * screenCap n δ + screenShift n a a' k k' := by
  rw [estimatedScreen_eq hn hk hk', estimatedScreen_eq_markupScreen hb]
  have hcap := mul_le_mul_of_nonneg_left (screen_le_screenCap_every hb hk hn hδ0 hδ hσ h)
    (div_pos (sub_pos.mpr hk) (sub_pos.mpr hk')).le
  linarith

end Leancollusion
