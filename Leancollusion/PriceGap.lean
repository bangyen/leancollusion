/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-!
# The function whose root is the Nash price in the simulations' market

Theorems 39 to 43 use `priceGap`. It is quadratic in the price, positive at cost and negative at
`a`. So it has one root in between, and its sign tells on which side of the root a price is.

## Definitions

* `priceGap`: positive below the Nash price and negative above it.

## Theorems

* `exists_priceGap_eq_mul`: how the sign of `priceGap` depends on its root.
* `priceGap_pos_iff`: `priceGap` is positive exactly below its root.
* `priceGap_neg_iff`: it is negative exactly above its root.
* `exists_priceGap_eq_zero`: there is a root between cost and `a`.
-/

@[expose] public section

namespace Leancollusion

variable {n : ℕ} {a k γ P : ℝ}

/-- Zero at the Nash price, positive below it and negative above it. Shares are proportional to one
over the price to the power `γ`. -/
def priceGap (n : ℕ) (γ a k P : ℝ) : ℝ :=
  n * P * (a - P) - (P - k) * (γ * ((n : ℝ) - 1) * (a - P) + P)

/-- Between cost and `a`, `priceGap` has the opposite sign to the distance from its root. -/
theorem exists_priceGap_eq_mul (hn : 0 < n) (hk : 0 < k) (hkP : k < P) (hPa : P < a)
    (hP : priceGap n γ a k P = 0) {x : ℝ} (hkx : k ≤ x) (hxa : x ≤ a) :
    ∃ c < 0, priceGap n γ a k x = (x - P) * c := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- Divide out the root. What is left is linear and negative at both ends.
  let L : ℝ → ℝ := fun y => (γ * ((n : ℝ) - 1) - n - 1) * (y + P) +
    (n * a - γ * ((n : ℝ) - 1) * (a + k) + k)
  have hfac : ∀ y, priceGap n γ a k y = (y - P) * L y := by
    intro y
    have : priceGap n γ a k y - priceGap n γ a k P = (y - P) * L y := by
      simp only [priceGap, L]
      ring
    rwa [hP, sub_zero] at this
  have hLk : L k < 0 := by
    have h : 0 < priceGap n γ a k k := by
      rw [priceGap, sub_self, zero_mul, sub_zero]
      exact mul_pos (mul_pos hn0 hk) (by linarith)
    rw [hfac] at h
    exact neg_of_mul_pos_right h (by linarith)
  have hLa : L a < 0 := by
    have h : priceGap n γ a k a < 0 := by
      have := mul_pos (show 0 < a - k by linarith) (show 0 < a by linarith)
      rw [priceGap, sub_self, mul_zero, mul_zero]
      linarith
    rw [hfac] at h
    exact neg_of_mul_neg_right h (by linarith)
  have hL : L x < 0 := by
    rcases hxa.eq_or_lt with rfl | hxa
    · exact hLa
    · have h : (a - k) * L x = (a - x) * L k + (x - k) * L a := by
        simp only [L]
        ring
      have h1 := mul_neg_of_pos_of_neg (sub_pos.2 hxa) hLk
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hkx) hLa.le
      exact neg_of_mul_neg_right (h.trans_lt (by linarith)) (by linarith)
  exact ⟨L x, hL, hfac x⟩

/-- Between cost and `a`, `priceGap` is positive exactly below its root. -/
theorem priceGap_pos_iff (hn : 0 < n) (hk : 0 < k) (hkP : k < P) (hPa : P < a)
    (hP : priceGap n γ a k P = 0) {x : ℝ} (hkx : k ≤ x) (hxa : x ≤ a) :
    0 < priceGap n γ a k x ↔ x < P := by
  obtain ⟨c, hc, h⟩ := exists_priceGap_eq_mul hn hk hkP hPa hP hkx hxa
  rw [h, ← sub_neg (a := x)]
  exact ⟨fun h => neg_of_mul_pos_left h hc.le, fun h => mul_pos_of_neg_of_neg h hc⟩

/-- Between cost and `a`, `priceGap` is negative exactly above its root. -/
theorem priceGap_neg_iff (hn : 0 < n) (hk : 0 < k) (hkP : k < P) (hPa : P < a)
    (hP : priceGap n γ a k P = 0) {x : ℝ} (hkx : k ≤ x) (hxa : x ≤ a) :
    priceGap n γ a k x < 0 ↔ P < x := by
  obtain ⟨c, hc, h⟩ := exists_priceGap_eq_mul hn hk hkP hPa hP hkx hxa
  rw [h, ← sub_pos (a := x)]
  exact ⟨fun h => pos_of_mul_neg_left h hc.le, fun h => mul_neg_of_pos_of_neg h hc⟩

/-- There is a root between cost and `a`. -/
theorem exists_priceGap_eq_zero (hn : 0 < n) (hk : 0 < k) (hka : k < a) :
    ∃ P, 0 < P ∧ k < P ∧ P < a ∧ priceGap n γ a k P = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : 0 < priceGap n γ a k k := by
    rw [priceGap, sub_self, zero_mul, sub_zero]
    exact mul_pos (mul_pos hn0 hk) (sub_pos.2 hka)
  have hhigh : priceGap n γ a k a < 0 := by
    have := mul_pos (sub_pos.2 hka) (hk.trans hka)
    rw [priceGap, sub_self, mul_zero, mul_zero]
    linarith
  have hcont : Continuous (priceGap n γ a k) := by
    unfold priceGap
    fun_prop
  obtain ⟨P, ⟨hkP, hPa⟩, hP⟩ := intermediate_value_Ioo' hka.le hcont.continuousOn ⟨hhigh, hlow⟩
  exact ⟨P, hk.trans hkP, hkP, hPa, hP⟩

end Leancollusion
