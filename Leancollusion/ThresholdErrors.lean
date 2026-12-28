/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.MeasurementError

/-!
# Theorem 35: how much error a screen can bear

An authority flags a market when its markup screen reads more than a threshold. It only knows the
demand intercept up to an error of `η` and the marginal cost up to one of `ε`. A useful threshold
never flags the Nash price, and always flags prices whose true reading is at least `s`, whatever the
true values are.

Such a threshold exists iff
`((n - 1) * s + 4) * η + (4 * n - (n - 1) * s) * ε < s * (n - 1) * (a' - k')`, where `a'` and `k'`
are the estimates. For full collusion, `s = 1`. Then with costs alone in doubt, an error of
`(n - 1) / (3 * n + 1)` of the margin `a' - k'` is too much. That is one seventh for two firms, and
less than one third for any number.

Turned around, errors hide every reading up to `smallestReading`. By Theorem 33 that can be worth a
lot to the firms. The slope of demand does not matter, and the price is observed exactly.

## Definitions

* `priceAtReading`: the price whose true reading is `r`.
* `SeparatesWithin`: a threshold that works for all possible true values.
* `smallestReading`: the reading that a cartel must exceed to be found reliably.

## Theorems

* `estimatedScreen_priceAtReading`: the reading from estimates, from the true one and the errors.
* `estimatedScreen_priceAtReading_self`: with exact estimates it is the true one.
* `lowest_reading_le`: how low the reading of a cartel can be.
* `exists_threshold_iff`: when a useful threshold exists.
* `exists_threshold_iff_smallestReading`: the same, as a bound on the true reading.
-/

@[expose] public section

namespace Leancollusion

variable {n : ℕ} {a k a' k' η ε s : ℝ}

/-- The price whose true reading is `r`: the Nash price at `0` and the monopoly price at `1`. -/
noncomputable def priceAtReading (n : ℕ) (a k r : ℝ) : ℝ :=
  (1 - r) * ((a + n * k) / ((n : ℝ) + 1)) + r * ((a + k) / 2)

/-- For all true values within `η` and `ε` of the estimates, the screen reads at most `τ` at the
Nash price, and more than `τ` at every price with a true reading of at least `s`. -/
def SeparatesWithin (n : ℕ) (a' k' η ε s τ : ℝ) : Prop :=
  ∀ a k, |a - a'| ≤ η → |k - k'| ≤ ε →
    estimatedScreen n a' k' (priceAtReading n a k 0) ≤ τ ∧
      ∀ r, s ≤ r → τ < estimatedScreen n a' k' (priceAtReading n a k r)

/-- The least true reading that a cartel must exceed so that some threshold always finds it. -/
noncomputable def smallestReading (n : ℕ) (a' k' η ε : ℝ) : ℝ :=
  4 * (η + n * ε) / (((n : ℝ) - 1) * (a' - k' - η + ε))

/-- The reading from estimates, at a price with a true reading of `r`. -/
theorem estimatedScreen_priceAtReading (hn : 2 ≤ n) (hk : k' < a') (a k r : ℝ) :
    estimatedScreen n a' k' (priceAtReading n a k r) =
      (r * (((n : ℝ) - 1) * (a - k)) + 2 * ((a - a') + n * (k - k'))) /
        (((n : ℝ) - 1) * (a' - k')) := by
  have hprice : ((n : ℝ) + 1) * priceAtReading n a k r =
      a + n * k + r * (((n : ℝ) - 1) * (a - k)) / 2 := by
    unfold priceAtReading
    field_simp
    ring
  rw [estimatedScreen_formula hn hk, hprice]
  ring

/-- With exact estimates, `priceAtReading` has the reading it is named for. -/
theorem estimatedScreen_priceAtReading_self (hn : 2 ≤ n) (hk : k < a) (r : ℝ) :
    estimatedScreen n a k (priceAtReading n a k r) = r := by
  have hD : ((n : ℝ) - 1) * (a - k) ≠ 0 :=
    (mul_pos (sub_pos.2 (by exact_mod_cast hn)) (sub_pos.2 hk)).ne'
  rw [estimatedScreen_priceAtReading hn hk, sub_self, sub_self, mul_zero, add_zero, mul_zero,
    add_zero, mul_div_cancel_right₀ _ hD]

/-- The lowest that a reading can be, up to the factor `(n - 1) * (a' - k')`, when the true one is
at least `s`. -/
theorem lowest_reading_le (hn : 2 ≤ n) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : (((n : ℝ) - 1) * s + 4) * η + (4 * n - ((n : ℝ) - 1) * s) * ε <
      s * (((n : ℝ) - 1) * (a' - k')))
    (ha : |a - a'| ≤ η) (hk' : |k - k'| ≤ ε) {r : ℝ} (hr : s ≤ r) :
    s * (((n : ℝ) - 1) * (a' - k')) - (((n : ℝ) - 1) * s + 2) * η -
        (2 * n - ((n : ℝ) - 1) * s) * ε ≤
      r * (((n : ℝ) - 1) * (a - k)) + 2 * ((a - a') + n * (k - k')) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsn0 : 0 ≤ ((n : ℝ) - 1) * s := mul_nonneg (by linarith) hs0
  have hsn : ((n : ℝ) - 1) * s ≤ n - 1 := mul_le_of_le_one_right (by linarith) hs1
  rw [abs_le] at ha hk'
  -- The errors leave demand above costs, so a higher true reading gives a higher one here.
  have hpos : 0 < ((n : ℝ) - 1) * s * (a' - k' - η - ε) := by
    have := mul_nonneg (show 0 ≤ 4 * (n : ℝ) - 2 * (((n : ℝ) - 1) * s) by linarith) hε
    linarith
  have hak : 0 ≤ a - k := by linarith [pos_of_mul_pos_right hpos hsn0]
  have h1 := mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 1) hak)
  have h2 := mul_le_mul_of_nonneg_left ha.1 (show 0 ≤ ((n : ℝ) - 1) * s + 2 by linarith)
  have h3 := mul_le_mul_of_nonneg_left hk'.1
    (show 0 ≤ 2 * (n : ℝ) - ((n : ℝ) - 1) * s by linarith)
  linarith

/-- **Theorem 35:** some threshold tells every true reading of at least `s` from the Nash price, for
all true values within `η` and `ε` of the estimates, iff the errors are small enough. -/
theorem exists_threshold_iff (hn : 2 ≤ n) (hk : k' < a') (hη : 0 ≤ η) (hε : 0 ≤ ε) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    (∃ τ, SeparatesWithin n a' k' η ε s τ) ↔
      (((n : ℝ) - 1) * s + 4) * η + (4 * n - ((n : ℝ) - 1) * s) * ε <
        s * (((n : ℝ) - 1) * (a' - k')) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hD : 0 < ((n : ℝ) - 1) * (a' - k') := mul_pos (by linarith) (sub_pos.2 hk)
  constructor
  · rintro ⟨τ, h⟩
    -- Compare the largest reading of competitive firms with the smallest of a cartel.
    have h1 := (h (a' + η) (k' + ε) (by rw [add_sub_cancel_left, abs_of_nonneg hη])
      (by rw [add_sub_cancel_left, abs_of_nonneg hε])).1
    have h2 := (h (a' - η) (k' - ε) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hη])
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hε])).2 s le_rfl
    rw [estimatedScreen_priceAtReading hn hk] at h1 h2
    have := (div_lt_div_iff_of_pos_right hD).1 (h1.trans_lt h2)
    linarith
  · intro h
    refine ⟨2 * (η + n * ε) / (((n : ℝ) - 1) * (a' - k')), fun a k ha hk' => ?_⟩
    simp only [estimatedScreen_priceAtReading hn hk, div_le_div_iff_of_pos_right hD,
      div_lt_div_iff_of_pos_right hD]
    refine ⟨?_, fun r hr => ?_⟩
    · linarith [(abs_le.1 ha).2, mul_le_mul_of_nonneg_left (abs_le.1 hk').2 n.cast_nonneg]
    · linarith [lowest_reading_le hn hη hε hs0 hs1 h ha hk' hr]

/-- The same condition as a bound on the reading: errors hide exactly those up to
`smallestReading`. -/
theorem exists_threshold_iff_smallestReading (hn : 2 ≤ n) (hk : k' < a') (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη' : η < a' - k' + ε) :
    (∃ τ, SeparatesWithin n a' k' η ε s τ) ↔ smallestReading n a' k' η ε < s := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hn)
  rw [exists_threshold_iff hn hk hη hε hs0 hs1, smallestReading,
    div_lt_iff₀ (mul_pos hn1 (by linarith))]
  constructor <;> intro h <;> linarith

end Leancollusion
