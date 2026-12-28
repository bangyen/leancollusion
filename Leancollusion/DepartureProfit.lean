/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
public import Leancollusion.PriceGap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The best price against given rivals in the simulations' market

A firm that alone changes its price earns more as long as `departureSlope` is positive. Times the
price, this slope only falls, so the point where it is zero is the best price. Theorem 39 uses this.

## Definitions

* `departureProfit`: what a firm earns when it names `x`, while there is demand.
* `departureSlope`: how fast that grows, relative to itself.

## Theorems

* `hasDerivAt_departureProfit`: the derivative of `departureProfit`.
* `mul_departureSlope_le`: the slope times the price falls with the price.
* `departureSlope_eq_zero_iff`: at the common price the slope is zero iff `priceGap` is.
* `departureProfit_nonneg`: while there is demand, a price above cost loses nothing.
* `departureProfit_le_of_slope_nonneg`: where the slope is not negative, lower prices are no better.
* `departureProfit_le_of_slope_nonpos`: where it is not positive, higher prices are no better.
* `forall_le_departureProfit_iff`: a price is the best one iff the slope there is zero.
-/

@[expose] public section

namespace Leancollusion

variable {n : ℕ} {a k γ c B P x : ℝ}

/-- What a firm earns when it names `x`, while there is demand. Its rivals' prices sum to `B`, and
their prices to the power `-γ` sum to `c`. -/
noncomputable def departureProfit (n : ℕ) (γ a k c B x : ℝ) : ℝ :=
  (x - k) * (x ^ (-γ) / (x ^ (-γ) + c)) * (a - (x + B) / n)

/-- The derivative of `departureProfit`, divided by `departureProfit`. -/
noncomputable def departureSlope (n : ℕ) (γ a k c B x : ℝ) : ℝ :=
  1 / (x - k) - γ * (c / (x ^ (-γ) + c)) / x - 1 / (n * a - B - x)

/-- The derivative of `departureProfit`, between cost and the price at which demand is gone. -/
theorem hasDerivAt_departureProfit (hn : 0 < n) (hk : 0 < k) (hc : 0 ≤ c) (hkx : k < x)
    (hx : x < n * a - B) :
    HasDerivAt (departureProfit n γ a k c B)
      (departureProfit n γ a k c B x * departureSlope n γ a k c B x) x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 < x := hk.trans hkx
  have hs : 0 < x ^ (-γ) := Real.rpow_pos_of_pos hx0 _
  have hw : 0 < x ^ (-γ) + c := by positivity
  have hpow : HasDerivAt (fun x : ℝ => x ^ (-γ)) (-γ * x ^ (-γ) / x) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := -γ) (.inl hx0.ne')
    rwa [Real.rpow_sub_one hx0.ne', ← mul_div_assoc] at h
  have hshare := hpow.fun_div (hpow.add_const c) hw.ne'
  have hdemand : HasDerivAt (fun x : ℝ => a - (x + B) / n) (-(1 / n)) x :=
    (((hasDerivAt_id' x).add_const _).div_const _).const_sub _
  refine (((((hasDerivAt_id' x).sub_const k).fun_mul hshare).fun_mul hdemand)).congr_deriv ?_
  have h1 : x - k ≠ 0 := (sub_pos.2 hkx).ne'
  have h2 : n * a - B - x ≠ 0 := (sub_pos.2 hx).ne'
  have h3 : a - (x + B) / n = (n * a - B - x) / n := by
    field_simp
    ring
  unfold departureProfit departureSlope
  rw [h3]
  generalize n * a - B - x = A at *
  generalize x ^ (-γ) = s at *
  field_simp
  ring

/-- Times the price, the slope falls as the price rises. -/
theorem mul_departureSlope_le (hk : 0 < k) (hγ : 0 ≤ γ) (hc : 0 ≤ c) {y : ℝ}
    (hkx : k < x) (hxy : x ≤ y) (hy : y < n * a - B) :
    y * departureSlope n γ a k c B y ≤ x * departureSlope n γ a k c B x := by
  have hx0 : 0 < x := hk.trans hkx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hform : ∀ z, 0 < z → z * departureSlope n γ a k c B z =
      z / (z - k) - γ * (c / (z ^ (-γ) + c)) -
        z / (n * a - B - z) := by
    intro z hz
    rw [departureSlope, mul_sub, mul_sub, mul_div_cancel₀ _ hz.ne', mul_one_div, mul_one_div]
  rw [hform x hx0, hform y hy0]
  have h1 : y / (y - k) ≤ x / (x - k) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hxy hk.le]
  have h2 : c / (x ^ (-γ) + c) ≤
      c / (y ^ (-γ) + c) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hx0 hxy (neg_nonpos.2 hγ)
    have := Real.rpow_pos_of_pos hy0 (-γ)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h3 : x / (n * a - B - x) ≤ y / (n * a - B - y) :=
    div_le_div₀ hy0.le hxy (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left h2 hγ]

/-- At the common price the slope is zero iff `priceGap` is. -/
theorem departureSlope_eq_zero_iff (hn : 0 < n) (hk : 0 < k) (hkP : k < P) (hPa : P < a) :
    departureSlope n γ a k (((n : ℝ) - 1) * P ^ (-γ)) (((n : ℝ) - 1) * P) P = 0 ↔
      priceGap n γ a k P = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : 0 < P := hk.trans hkP
  have hu : 0 < P ^ (-γ) := Real.rpow_pos_of_pos hP _
  have h1 : 0 < P - k := sub_pos.2 hkP
  have h2 : 0 < a - P := sub_pos.2 hPa
  have h : priceGap n γ a k P = n * P * (P - k) * (a - P) *
      departureSlope n γ a k (((n : ℝ) - 1) * P ^ (-γ)) (((n : ℝ) - 1) * P) P := by
    rw [departureSlope, show n * a - ((n : ℝ) - 1) * P - P = n * (a - P) by ring,
      show P ^ (-γ) + ((n : ℝ) - 1) * P ^ (-γ) = n * P ^ (-γ) by ring, priceGap]
    field_simp
    ring
  rw [h, mul_eq_zero, or_iff_right (by positivity)]

/-- Between cost and the price at which demand is gone, `departureProfit` is not negative. -/
theorem departureProfit_nonneg (hn : 0 < n) (hk : 0 < k) (hc : 0 ≤ c) (hkx : k < x)
    (hx : x < n * a - B) : 0 ≤ departureProfit n γ a k c B x := by
  have := Real.rpow_pos_of_pos (hk.trans hkx) (-γ)
  refine mul_nonneg (mul_nonneg (sub_pos.2 hkx).le (by positivity)) ?_
  rw [sub_nonneg, div_le_iff₀ (by exact_mod_cast hn)]
  linarith

/-- If the slope at a price is not negative, no lower price earns more. -/
theorem departureProfit_le_of_slope_nonneg (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hkx : k < x) (hxP : x ≤ P) (hPA : P < n * a - B) (h0 : 0 ≤ departureSlope n γ a k c B P) :
    departureProfit n γ a k c B x ≤ departureProfit n γ a k c B P := by
  have hderiv := fun z (hz : z ∈ Set.Icc x P) => hasDerivAt_departureProfit (γ := γ) hn hk hc
    (hkx.trans_le hz.1) (hz.2.trans_lt hPA)
  refine monotoneOn_of_deriv_nonneg (convex_Icc x P)
    (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) ⟨le_rfl, hxP⟩ ⟨hxP, le_rfl⟩ hxP
  have hz := interior_subset hz
  have hkz := hkx.trans_le hz.1
  rw [(hderiv z hz).deriv]
  refine mul_nonneg (departureProfit_nonneg hn hk hc hkz (hz.2.trans_lt hPA)) ?_
  have h := mul_departureSlope_le (γ := γ) hk hγ hc hkz hz.2 hPA
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (hk.trans (hkz.trans_le hz.2)).le h0).trans h)
    (hk.trans hkz)

/-- If the slope at a price is not positive, no higher price at which there is demand earns more. -/
theorem departureProfit_le_of_slope_nonpos (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hkP : k < P) (hPx : P ≤ x) (hx : x < n * a - B) (h0 : departureSlope n γ a k c B P ≤ 0) :
    departureProfit n γ a k c B x ≤ departureProfit n γ a k c B P := by
  have hderiv := fun z (hz : z ∈ Set.Icc P x) => hasDerivAt_departureProfit (γ := γ) hn hk hc
    (hkP.trans_le hz.1) (hz.2.trans_lt hx)
  refine antitoneOn_of_deriv_nonpos (convex_Icc P x)
    (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) ⟨le_rfl, hPx⟩ ⟨hPx, le_rfl⟩ hPx
  have hz := interior_subset hz
  have hkz := hkP.trans_le hz.1
  rw [(hderiv z hz).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos
    (departureProfit_nonneg hn hk hc hkz (hz.2.trans_lt hx)) ?_
  have h := mul_departureSlope_le (γ := γ) hk hγ hc hkP hz.1 (hz.2.trans_lt hx)
  exact nonpos_of_mul_nonpos_right
    (h.trans (mul_nonpos_of_nonneg_of_nonpos (hk.trans hkP).le h0)) (hk.trans hkz)

/-- A price above cost at which there is demand is the best one iff the slope there is zero. -/
theorem forall_le_departureProfit_iff (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hkP : k < P) (hPA : P < n * a - B) :
    (∀ x : {p : ℝ // 0 < p}, (x.val - k) * (x.val ^ (-γ) / (x.val ^ (-γ) + c)) *
        max 0 (a - (x.val + B) / n) ≤ departureProfit n γ a k c B P) ↔
      departureSlope n γ a k c B P = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : 0 < P := hk.trans hkP
  have hpos : 0 < departureProfit n γ a k c B P := by
    have := Real.rpow_pos_of_pos hP (-γ)
    refine mul_pos (mul_pos (sub_pos.2 hkP) (by positivity)) ?_
    rw [sub_pos, div_lt_iff₀ hn0]
    linarith
  have hdem : ∀ x : ℝ, x < n * a - B → 0 ≤ a - (x + B) / n := by
    intro x hx
    rw [sub_nonneg, div_le_iff₀ hn0]
    linarith
  constructor
  · intro h
    have hmax : IsLocalMax (departureProfit n γ a k c B) P := by
      filter_upwards [gt_mem_nhds hPA, lt_mem_nhds hP] with x hx hx0
      have := h ⟨x, hx0⟩
      rwa [max_eq_right (hdem x hx)] at this
    exact (mul_eq_zero.1 (hmax.hasDerivAt_eq_zero
      (hasDerivAt_departureProfit hn hk hc hkP hPA))).resolve_left hpos.ne'
  · intro h0 x
    have hs := Real.rpow_pos_of_pos x.2 (-γ)
    rcases le_or_gt x.val k with hxk | hkx
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxk)
        (by positivity)) (le_max_left _ _)).trans hpos.le
    · rcases lt_or_ge x.val (n * a - B) with hx | hx
      · rw [max_eq_right (hdem _ hx)]
        rcases le_total x.val P with hxP | hPx
        · exact departureProfit_le_of_slope_nonneg hn hk hγ hc hkx hxP hPA h0.ge
        · exact departureProfit_le_of_slope_nonpos hn hk hγ hc hkP hPx hx h0.le
      · rw [max_eq_left, mul_zero]
        · exact hpos.le
        · rw [sub_nonpos, le_div_iff₀ hn0]
          linarith

end Leancollusion
