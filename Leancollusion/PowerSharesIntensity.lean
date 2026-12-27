/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PowerSharesScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Theorem 43: how strongly customers must react to prices

In the regulator simulations, shares are proportional to one over the price to the power
`competition_intensity`, here `γ`. Theorems 39 to 42 take its default of `2`. For any `γ`, a common
Nash price is a root of `priceGap`, and it is below the best common price iff
`a + k < γ * (a - k)`. So for `γ ≤ 1` the markup screen's scale never makes
sense, whatever the costs.

That case occurs. With `use_enhanced_market_shares` the code multiplies the power by `0.4`, so the
default becomes `0.8`. The code also gives firms different qualities there, and this file does not.

For powers other than `2`, this does not show that a common Nash price exists.

## Definitions

* `intensityGame`: the game with any power.

## Theorems

* `intensityGame_two`: with the power `2` it is `powerGame`.
* `intensityGame_deviation`: what a firm earns when it alone changes its price.
* `priceGap_eq_zero_of_isNash`: a common Nash price is a root of `priceGap`.
* `intensity_nash_lt_best_iff`: when it is below the best common price.
* `best_le_nash_of_intensity_le_one`: with a power of at most one, it never is.
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.GameTheory

variable {n : ℕ} {a k γ : ℝ}

/-- As `powerGame`, but shares are proportional to one over the price to the power `γ`. -/
noncomputable def intensityGame (n : ℕ) (γ a k : ℝ) :
    StrategicGame (Fin n) (fun _ => {p : ℝ // 0 < p}) ℝ where
  payoff i p := ((p i).val - k) * ((p i).val ^ (-γ) / ∑ j, (p j).val ^ (-γ)) *
    max 0 (a - (∑ j, (p j).val) / n)

/-- With the default power this is `powerGame`. -/
theorem intensityGame_two : intensityGame n 2 a k = powerGame n a k := by
  have h : ∀ p : {p : ℝ // 0 < p}, p.val ^ (-2 : ℝ) = (p.val ^ 2)⁻¹ := fun p => by
    rw [Real.rpow_neg p.2.le, Real.rpow_two]
  simp only [intensityGame, powerGame, h]

/-- What a firm earns when it alone names `x`. -/
theorem intensityGame_deviation (hn : 0 < n) (P x : {p : ℝ // 0 < p}) (i : Fin n) :
    (intensityGame n γ a k).payoff i (Function.update (samePrice n P) i x) =
      (x.val - k) * (x.val ^ (-γ) / (x.val ^ (-γ) + ((n : ℝ) - 1) * P.val ^ (-γ))) *
        max 0 (a - (x.val + ((n : ℝ) - 1) * P.val) / n) := by
  change ((Function.update (samePrice n P) i x i).val - k) * _ * _ = _
  rw [sum_update_samePrice hn P x i fun p => p.val ^ (-γ),
    sum_update_samePrice hn P x i fun p => p.val, Function.update_self]

/-- A common Nash price between cost and `a` is a root of `priceGap`. -/
theorem priceGap_eq_zero_of_isNash (hn : 0 < n) (P : {p : ℝ // 0 < p}) (hPa : P.val < a)
    (hP : (intensityGame n γ a k).IsNash (samePrice n P)) : priceGap n γ a k P.val = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 := P.2
  set u := P.val ^ (-γ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hP0 _
  let f : ℝ → ℝ := fun x => (x - k) * (x ^ (-γ) / (x ^ (-γ) + ((n : ℝ) - 1) * u)) *
    (a - (x + ((n : ℝ) - 1) * P.val) / n)
  have hmean : a - (P.val + ((n : ℝ) - 1) * P.val) / n = a - P.val := by
    field_simp
    ring
  have hsum : u + ((n : ℝ) - 1) * u = n * u := by ring
  -- The common price is a local maximum of what the firm earns.
  have hmax : IsLocalMax f P.val := by
    have hdem : ∀ᶠ x in nhds P.val, 0 < a - (x + ((n : ℝ) - 1) * P.val) / n :=
      (by fun_prop : Continuous fun x : ℝ => a - (x + ((n : ℝ) - 1) * P.val) / n).continuousAt
        |>.eventually (lt_mem_nhds ((sub_pos.2 hPa).trans_eq hmean.symm))
    filter_upwards [hdem, lt_mem_nhds hP0] with x hx hx0
    have h := (StrategicGame.isNash_iff _ _).1 hP ⟨0, hn⟩ ⟨x, hx0⟩
    rw [← Function.update_eq_self ⟨0, hn⟩ (samePrice n P)] at h
    rw [Function.update_idem] at h
    change _ ≤ (intensityGame n γ a k).payoff _ (Function.update (samePrice n P) _ P) at h
    rw [intensityGame_deviation hn, intensityGame_deviation hn, max_eq_right hx.le, hmean,
      max_eq_right (sub_pos.2 hPa).le] at h
    simp only [f, hmean]
    exact h
  have hpow : HasDerivAt (fun x : ℝ => x ^ (-γ)) (-γ * u / P.val) P.val := by
    have h := Real.hasDerivAt_rpow_const (x := P.val) (p := -γ) (.inl hP0.ne')
    rwa [Real.rpow_sub_one hP0.ne', ← mul_div_assoc] at h
  have hshare := hpow.div (hpow.add_const (((n : ℝ) - 1) * u))
    (by rw [← hu, hsum]; positivity)
  have hdemand : HasDerivAt (fun x : ℝ => a - (x + ((n : ℝ) - 1) * P.val) / n) (-(1 / n)) P.val :=
    (((hasDerivAt_id P.val).add_const _).div_const _).const_sub _
  have hder := (((hasDerivAt_id P.val).sub_const k).mul hshare).mul hdemand
  have hzero := IsLocalMax.hasDerivAt_eq_zero (f := f) hmax hder
  simp only [Pi.mul_apply, Pi.div_apply, id_eq, ← hu, hsum, hmean, one_mul] at hzero
  -- Up to a positive factor, the derivative is `priceGap`.
  calc priceGap n γ a k P.val = n ^ 2 * P.val * ((u / (n * u) + (P.val - k) *
        ((-γ * u / P.val * (n * u) - u * (-γ * u / P.val)) / (n * u) ^ 2)) * (a - P.val) +
          (P.val - k) * (u / (n * u)) * -(1 / n)) := by
        unfold priceGap
        field_simp
        ring
    _ = 0 := by rw [hzero, mul_zero]

/-- **Theorem 43:** a common Nash price is below the best common price iff
`a + k < γ * (a - k)`. -/
theorem intensity_nash_lt_best_iff (hn : 2 ≤ n) (hk : 0 < k) (P : {p : ℝ // 0 < p})
    (hkP : k < P.val) (hPa : P.val < a) (hP : (intensityGame n γ a k).IsNash (samePrice n P)) :
    P.val < (a + k) / 2 ↔ a + k < γ * (a - k) :=
  root_lt_best_iff hn hk hkP hPa (priceGap_eq_zero_of_isNash (by omega) P hPa hP)

/-- If the power is at most one, competing firms never charge less than the best common price. -/
theorem best_le_nash_of_intensity_le_one (hn : 2 ≤ n) (hk : 0 < k) (hγ : γ ≤ 1)
    (P : {p : ℝ // 0 < p}) (hkP : k < P.val) (hPa : P.val < a)
    (hP : (intensityGame n γ a k).IsNash (samePrice n P)) : (a + k) / 2 ≤ P.val := by
  rw [← not_lt, intensity_nash_lt_best_iff hn hk P hkP hPa hP, not_lt]
  linarith [mul_le_mul_of_nonneg_right hγ (by linarith : 0 ≤ a - k)]

end Leancollusion
