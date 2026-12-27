/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PriceGap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# The best departure from a common price in the simulations' market

A firm that alone changes its price earns more as long as `departureSlope` is positive. Times the
price, this slope only falls, so the point where it is zero is the best price. Theorem 39 uses this.

## Definitions

* `departureProfit`: what a firm earns when it alone names `x`, while there is demand.
* `departureSlope`: how fast that grows, relative to itself.

## Theorems

* `hasDerivAt_departureProfit`: the derivative of `departureProfit`.
* `mul_departureSlope_le`: the slope times the price falls with the price.
* `departureSlope_eq_zero_iff`: at the common price the slope is zero iff `priceGap` is.
* `departureProfit_le`: if the slope is zero at the common price, no other price earns more.
-/

@[expose] public section

namespace Leancollusion

variable {n : ℕ} {a k γ P x : ℝ}

/-- What a firm earns when it alone names `x`, while there is demand. -/
noncomputable def departureProfit (n : ℕ) (γ a k P x : ℝ) : ℝ :=
  (x - k) * (x ^ (-γ) / (x ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ))) *
    (a - (x + ((n : ℝ) - 1) * P) / n)

/-- The derivative of `departureProfit`, divided by `departureProfit`. -/
noncomputable def departureSlope (n : ℕ) (γ a k P x : ℝ) : ℝ :=
  1 / (x - k) - γ * (((n : ℝ) - 1) * P ^ (-γ) / (x ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ))) / x -
    1 / (n * a - ((n : ℝ) - 1) * P - x)

/-- The derivative of `departureProfit`, between cost and the price at which demand is gone. -/
theorem hasDerivAt_departureProfit (hn : 0 < n) (hk : 0 < k) (hP : 0 < P) (hkx : k < x)
    (hx : x < n * a - ((n : ℝ) - 1) * P) :
    HasDerivAt (departureProfit n γ a k P)
      (departureProfit n γ a k P x * departureSlope n γ a k P x) x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hx0 : 0 < x := hk.trans hkx
  have hu : 0 < P ^ (-γ) := Real.rpow_pos_of_pos hP _
  have hs : 0 < x ^ (-γ) := Real.rpow_pos_of_pos hx0 _
  have hw : 0 < x ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ) := by positivity
  have hpow : HasDerivAt (fun x : ℝ => x ^ (-γ)) (-γ * x ^ (-γ) / x) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := -γ) (.inl hx0.ne')
    rwa [Real.rpow_sub_one hx0.ne', ← mul_div_assoc] at h
  have hshare := hpow.fun_div (hpow.add_const (((n : ℝ) - 1) * P ^ (-γ))) hw.ne'
  have hdemand : HasDerivAt (fun x : ℝ => a - (x + ((n : ℝ) - 1) * P) / n) (-(1 / n)) x :=
    (((hasDerivAt_id' x).add_const _).div_const _).const_sub _
  refine (((((hasDerivAt_id' x).sub_const k).fun_mul hshare).fun_mul hdemand)).congr_deriv ?_
  have h1 : x - k ≠ 0 := (sub_pos.2 hkx).ne'
  have h2 : n * a - ((n : ℝ) - 1) * P - x ≠ 0 := (sub_pos.2 hx).ne'
  have h3 : a - (x + ((n : ℝ) - 1) * P) / n = (n * a - ((n : ℝ) - 1) * P - x) / n := by
    field_simp
    ring
  unfold departureProfit departureSlope
  rw [h3]
  generalize n * a - ((n : ℝ) - 1) * P - x = A at *
  generalize x ^ (-γ) = s at *
  generalize ((n : ℝ) - 1) * P ^ (-γ) = c at *
  field_simp
  ring

/-- Times the price, the slope falls as the price rises. -/
theorem mul_departureSlope_le (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hP : 0 < P) {y : ℝ}
    (hkx : k < x) (hxy : x ≤ y) (hy : y < n * a - ((n : ℝ) - 1) * P) :
    y * departureSlope n γ a k P y ≤ x * departureSlope n γ a k P x := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hx0 : 0 < x := hk.trans hkx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hu : 0 < P ^ (-γ) := Real.rpow_pos_of_pos hP _
  have hform : ∀ z, 0 < z → z * departureSlope n γ a k P z =
      z / (z - k) - γ * (((n : ℝ) - 1) * P ^ (-γ) / (z ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ))) -
        z / (n * a - ((n : ℝ) - 1) * P - z) := by
    intro z hz
    rw [departureSlope, mul_sub, mul_sub, mul_div_cancel₀ _ hz.ne', mul_one_div, mul_one_div]
  rw [hform x hx0, hform y hy0]
  have h1 : y / (y - k) ≤ x / (x - k) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hxy hk.le]
  have h2 : ((n : ℝ) - 1) * P ^ (-γ) / (x ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ)) ≤
      ((n : ℝ) - 1) * P ^ (-γ) / (y ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hx0 hxy (neg_nonpos.2 hγ)
    have := Real.rpow_pos_of_pos hy0 (-γ)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h3 : x / (n * a - ((n : ℝ) - 1) * P - x) ≤ y / (n * a - ((n : ℝ) - 1) * P - y) :=
    div_le_div₀ hy0.le hxy (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left h2 hγ]

/-- At the common price the slope is zero iff `priceGap` is. -/
theorem departureSlope_eq_zero_iff (hn : 0 < n) (hk : 0 < k) (hkP : k < P) (hPa : P < a) :
    departureSlope n γ a k P P = 0 ↔ priceGap n γ a k P = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : 0 < P := hk.trans hkP
  have hu : 0 < P ^ (-γ) := Real.rpow_pos_of_pos hP _
  have h1 : 0 < P - k := sub_pos.2 hkP
  have h2 : 0 < a - P := sub_pos.2 hPa
  have h : priceGap n γ a k P = n * P * (P - k) * (a - P) * departureSlope n γ a k P P := by
    rw [departureSlope, show n * a - ((n : ℝ) - 1) * P - P = n * (a - P) by ring,
      show P ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ) = n * P ^ (-γ) by ring, priceGap]
    field_simp
    ring
  rw [h, mul_eq_zero, or_iff_right (by positivity)]

/-- If the slope is zero at the common price, no other price at which there is demand earns more. -/
theorem departureProfit_le (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hkP : k < P) (hPa : P < a)
    (h0 : departureSlope n γ a k P P = 0) (hkx : k < x) (hx : x < n * a - ((n : ℝ) - 1) * P) :
    departureProfit n γ a k P x ≤ departureProfit n γ a k P P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hP : 0 < P := hk.trans hkP
  have hu : 0 < P ^ (-γ) := Real.rpow_pos_of_pos hP _
  have hPA : P < n * a - ((n : ℝ) - 1) * P := by linarith [mul_lt_mul_of_pos_left hPa hn0]
  have hnonneg : ∀ z, k < z → z < n * a - ((n : ℝ) - 1) * P → 0 ≤ departureProfit n γ a k P z := by
    intro z hkz hz
    have := Real.rpow_pos_of_pos (hk.trans hkz) (-γ)
    refine mul_nonneg (mul_nonneg (sub_pos.2 hkz).le (by positivity)) ?_
    rw [sub_nonneg, div_le_iff₀ hn0]
    linarith
  have hderiv := fun z (hkz : k < z) hz =>
    hasDerivAt_departureProfit (γ := γ) (a := a) (x := z) hn hk hP hkz hz
  rcases le_total x P with hxP | hPx
  · have hmono : MonotoneOn (departureProfit n γ a k P) (Set.Icc x P) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x P)
        (fun z hz => (hderiv z (hkx.trans_le hz.1) (hz.2.trans_lt hPA)).continuousAt
          |>.continuousWithinAt)
        (fun z hz => ?_) (fun z hz => ?_) <;> rw [interior_Icc] at hz
      · exact (hderiv z (hkx.trans hz.1) (hz.2.trans hPA)).differentiableAt.differentiableWithinAt
      · have hkz := hkx.trans hz.1
        rw [(hderiv z hkz (hz.2.trans hPA)).deriv]
        refine mul_nonneg (hnonneg z hkz (hz.2.trans hPA)) ?_
        have h := mul_departureSlope_le (γ := γ) hn hk hγ hP hkz hz.2.le hPA
        rw [h0, mul_zero] at h
        exact nonneg_of_mul_nonneg_right h (hk.trans hkz)
    exact hmono ⟨le_rfl, hxP⟩ ⟨hxP, le_rfl⟩ hxP
  · have hanti : AntitoneOn (departureProfit n γ a k P) (Set.Icc P x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc P x)
        (fun z hz => (hderiv z (hkP.trans_le hz.1) (hz.2.trans_lt hx)).continuousAt
          |>.continuousWithinAt)
        (fun z hz => ?_) (fun z hz => ?_) <;> rw [interior_Icc] at hz
      · exact (hderiv z (hkP.trans hz.1) (hz.2.trans hx)).differentiableAt.differentiableWithinAt
      · have hkz := hkP.trans hz.1
        rw [(hderiv z hkz (hz.2.trans hx)).deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (hnonneg z hkz (hz.2.trans hx)) ?_
        have h := mul_departureSlope_le (γ := γ) hn hk hγ hP hkP hz.1.le (hz.2.trans hx)
        rw [h0, mul_zero] at h
        exact nonpos_of_mul_nonpos_right h (hk.trans hkz)
    exact hanti ⟨le_rfl, hPx⟩ ⟨hPx, le_rfl⟩ hPx

end Leancollusion
