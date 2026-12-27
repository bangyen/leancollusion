/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PowerShares
public import Leancollusion.PriceGap
import Leancollusion.DepartureProfit
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-!
# Theorem 39: the Nash price in the simulations' market

The regulator simulations find the Nash price by a search on a grid. Here it is exact. For any power
`γ ≥ 0`, a common price between cost `k` and `a` is a Nash equilibrium iff it is a root of
`priceGap`, and there is exactly one. Only equilibria with a common price are covered.

## Theorems

* `intensity_isNash_iff`: a common price is a Nash equilibrium iff `priceGap` is zero.
* `existsUnique_intensity_isNash`: there is exactly one such price.
* `samePrice_isNash_iff`: the same criterion for the default power.
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.GameTheory

variable {n : ℕ} {a k γ : ℝ}

/-- **Theorem 39:** a common price between cost and `a` is a Nash equilibrium iff `priceGap` is zero
there. -/
theorem intensity_isNash_iff (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (P : {p : ℝ // 0 < p})
    (hkP : k < P.val) (hPa : P.val < a) :
    (intensityGame n γ a k).IsNash (samePrice n P) ↔ priceGap n γ a k P.val = 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hPA : P.val < n * a - ((n : ℝ) - 1) * P.val := by
    linarith [mul_lt_mul_of_pos_left hPa hn0]
  have hdem : ∀ x : ℝ, 0 ≤ a - (x + ((n : ℝ) - 1) * P.val) / n ↔
      x ≤ n * a - ((n : ℝ) - 1) * P.val := by
    intro x
    rw [sub_nonneg, div_le_iff₀ hn0]
    constructor <;> intro h <;> linarith
  have hdev : ∀ (i : Fin n) (x : {p : ℝ // 0 < p}), x.val ≤ n * a - ((n : ℝ) - 1) * P.val →
      (intensityGame n γ a k).payoff i (Function.update (samePrice n P) i x) =
        departureProfit n γ a k P.val x.val := by
    intro i x hx
    rw [intensityGame_deviation hn, max_eq_right ((hdem _).2 hx), departureProfit]
  have hself : ∀ i, (intensityGame n γ a k).payoff i (samePrice n P) =
      departureProfit n γ a k P.val P.val := fun i => by
    rw [← hdev i P hPA.le]
    exact congrArg _ (Function.update_eq_self i (samePrice n P)).symm
  rw [← departureSlope_eq_zero_iff hn hk hkP hPa, StrategicGame.isNash_iff]
  constructor
  · intro h
    have hmax : IsLocalMax (departureProfit n γ a k P.val) P.val := by
      filter_upwards [gt_mem_nhds hPA, lt_mem_nhds P.2] with x hx hx0
      have := h ⟨0, hn⟩ ⟨x, hx0⟩
      rwa [hself, hdev _ _ hx.le] at this
    have hpos : 0 < departureProfit n γ a k P.val P.val := by
      have hu := Real.rpow_pos_of_pos P.2 (-γ)
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
      refine mul_pos (mul_pos (sub_pos.2 hkP) (by positivity)) ?_
      rw [sub_pos, div_lt_iff₀ hn0]
      linarith
    exact (mul_eq_zero.1 (hmax.hasDerivAt_eq_zero
      (hasDerivAt_departureProfit hn hk P.2 hkP hPA))).resolve_left hpos.ne'
  · intro h0 i x
    have hzero : 0 ≤ departureProfit n γ a k P.val P.val := by
      rw [← hself i, ← Function.update_eq_self i (samePrice n P)]
      change 0 ≤ (intensityGame n γ a k).payoff i (Function.update (samePrice n P) i P)
      have hu := Real.rpow_pos_of_pos P.2 (-γ)
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
      rw [intensityGame_deviation hn]
      exact mul_nonneg (mul_nonneg (sub_pos.2 hkP).le (by positivity)) (le_max_left _ _)
    rw [hself]
    rcases le_or_gt x.val k with hxk | hkx
    · -- Below cost nothing is earned.
      refine le_trans ?_ hzero
      have hu := Real.rpow_pos_of_pos P.2 (-γ)
      have hs := Real.rpow_pos_of_pos x.2 (-γ)
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
      rw [intensityGame_deviation hn]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)) (le_max_left _ _)
    · rcases lt_or_ge x.val (n * a - ((n : ℝ) - 1) * P.val) with hx | hx
      · rw [hdev i x hx.le]
        exact departureProfit_le hn hk hγ hkP hPa h0 hkx hx
      · rw [intensityGame_deviation hn, max_eq_left, mul_zero]
        · exact hzero
        · rw [sub_nonpos, le_div_iff₀ hn0]
          linarith

/-- Exactly one common price between cost and `a` is a Nash equilibrium. -/
theorem existsUnique_intensity_isNash (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hka : k < a) :
    ∃! P : {p : ℝ // 0 < p}, k < P.val ∧ P.val < a ∧
      (intensityGame n γ a k).IsNash (samePrice n P) := by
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
  refine ⟨⟨P, hk.trans hkP⟩, ⟨hkP, hPa, (intensity_isNash_iff hn hk hγ _ hkP hPa).2 hP⟩, ?_⟩
  rintro Q ⟨hkQ, hQa, hQ⟩
  have hQ := (intensity_isNash_iff hn hk hγ Q hkQ hQa).1 hQ
  refine Subtype.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
  · exact ((priceGap_pos_iff hn hk hkQ hQa hQ hkP.le hPa.le).2 h).ne' hP
  · exact ((priceGap_pos_iff hn hk hkP hPa hP hkQ.le hQa.le).2 h).ne' hQ

/-- The criterion for the default power. -/
theorem samePrice_isNash_iff (hn : 0 < n) (hk : 0 < k) (P : {p : ℝ // 0 < p}) (hkP : k < P.val)
    (hPa : P.val < a) :
    (powerGame n a k).IsNash (samePrice n P) ↔ priceGap n 2 a k P.val = 0 := by
  rw [← intensityGame_two, intensity_isNash_iff hn hk two_pos.le P hkP hPa]

end Leancollusion
