/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.MonopolyGap
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Theorem 37: how many prices a screen needs

An authority sees prices with random noise and averages `T` of them. The noise has mean zero and
variance at most `v`. It may carry over: the covariance between prices `j` periods apart is at most
`v * ρ ^ j`, for some `ρ < 1`. Independent noise is the case `ρ = 0`. This file bounds how often the
markup screen is then wrong.

With a threshold of one half, the chance of flagging firms at the Nash price is at most
`4 * v * (1 + ρ) / (1 - ρ) / (T * g ^ 2)`, where `g` is the gap between the monopoly and Nash
prices. The chance of missing firms at the monopoly price has the same bound. So more periods make
random errors rare, although noise that lasts needs more of them. They do nothing about the errors
in Theorem 35, which are the same in every period.

The bounds come from Chebyshev's inequality. They hold for any distribution of the noise and are
often far from tight. The firms are assumed to keep the same true price throughout, and the
authority to know the true Nash and monopoly prices.

## Definitions

* `averagePrice`: the mean of the first `T` observed prices.
* `IsNoisyPrice`: observed prices with fading noise around a true price.
* `longRunVariance`: the variance that matters for averages over many periods.

## Theorems

* `isNoisyPrice_of_indep`: independent noise is the case `ρ = 0`.
* `sum_covariance_le`: how strongly one period's price moves with all others.
* `averagePrice_error_le`: how often the average is far from the true price.
* `screen_error_le`: how often the screen is far from its true reading.
* `false_alarm_le`: how often firms at the Nash price are flagged.
* `missed_cartel_le`: how often firms at the monopoly price are not flagged.
* `enough_periods`: how many periods make both errors rare.
-/

@[expose] public section

namespace Leancollusion

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {P : ℕ → Ω → ℝ} {T : ℕ} {p pN pM v ρ c ε : ℝ}

/-- The mean of the first `T` observed prices. -/
noncomputable def averagePrice (P : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range T, P t ω) / T

/-- The observed prices `P` have mean `p`, and the covariance between two of them that are `j`
periods apart is at most `v * ρ ^ j`. At `j = 0` this bounds their variance by `v`. -/
structure IsNoisyPrice (μ : Measure Ω) (P : ℕ → Ω → ℝ) (p v ρ : ℝ) : Prop where
  /-- Each price has a finite variance. -/
  memLp : ∀ t, MemLp (P t) 2 μ
  /-- The noise has mean zero. -/
  mean : ∀ t, ∫ ω, P t ω ∂μ = p
  /-- The noise fades over time. -/
  covariance_le : ∀ t j, cov[P t, P (t + j); μ] ≤ v * ρ ^ j

/-- The variance that matters for averages over many periods. -/
noncomputable def longRunVariance (v ρ : ℝ) : ℝ := v * (1 + ρ) / (1 - ρ)

/-- Independent noise with variance at most `v` is the case `ρ = 0`. -/
theorem isNoisyPrice_of_indep (hL : ∀ t, MemLp (P t) 2 μ) (hm : ∀ t, ∫ ω, P t ω ∂μ = p)
    (hv : ∀ t, variance (P t) μ ≤ v) (hP : Pairwise fun s t => IndepFun (P s) (P t) μ) :
    IsNoisyPrice μ P p v 0 where
  memLp := hL
  mean := hm
  covariance_le t j := by
    rcases j.eq_zero_or_pos with rfl | hj
    · rw [add_zero, covariance_self (hL t).aestronglyMeasurable.aemeasurable, pow_zero, mul_one]
      exact hv t
    · rw [(hP (by omega : t ≠ t + j)).covariance_eq_zero (hL _) (hL _), zero_pow hj.ne', mul_zero]

private theorem geom_sum_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ρ ^ j ≤ 1 / (1 - ρ) := by
  rw [le_div_iff₀ (sub_pos.2 hρ1), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hρ0 m)

/-- One period's price has a bounded total covariance with all the others. -/
theorem sum_covariance_le (hP : IsNoisyPrice μ P p v ρ) (hv : 0 ≤ v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {s : ℕ} (hs : s < T) :
    ∑ t ∈ Finset.range T, cov[P s, P t; μ] ≤ longRunVariance v ρ := by
  -- Earlier periods and later ones each give a geometric series.
  have hearly : ∑ t ∈ Finset.range s, cov[P s, P t; μ] ≤ v * ρ * (1 / (1 - ρ)) := by
    rw [← Finset.sum_range_reflect]
    refine (Finset.sum_le_sum (g := fun j => v * ρ * ρ ^ j) fun j hj => ?_).trans ?_
    · have hj := Finset.mem_range.1 hj
      have h := hP.covariance_le (s - 1 - j) (j + 1)
      rw [show s - 1 - j + (j + 1) = s by omega, covariance_comm] at h
      exact h.trans_eq (by ring)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_le hρ0 hρ1 s) (mul_nonneg hv hρ0)
  have hlate : ∑ t ∈ Finset.Ico s T, cov[P s, P t; μ] ≤ v * (1 / (1 - ρ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine (Finset.sum_le_sum fun j _ => hP.covariance_le s j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_le hρ0 hρ1 _) hv
  rw [← Finset.sum_range_add_sum_Ico _ hs.le]
  refine (add_le_add hearly hlate).trans_eq ?_
  unfold longRunVariance
  ring

variable [IsProbabilityMeasure μ]

/-- The average of `T` prices is rarely far from the true one. -/
theorem averagePrice_error_le (hP : IsNoisyPrice μ P p v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) (hc : 0 < c) :
    μ {ω | c ≤ |averagePrice P T ω - p|} ≤ ENNReal.ofReal (longRunVariance v ρ / (T * c ^ 2)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : MemLp (∑ t ∈ Finset.range T, P t) 2 μ :=
    memLp_finsetSum' _ fun t _ => hP.memLp t
  have hmean : ∫ ω, (∑ t ∈ Finset.range T, P t) ω ∂μ = T * p := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun t _ => (hP.memLp t).integrable one_le_two]
    simp only [hP.mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvar : variance (∑ t ∈ Finset.range T, P t) μ ≤ T * longRunVariance v ρ := by
    have hv : 0 ≤ v := by
      have h := hP.covariance_le 0 0
      rw [add_zero, covariance_self (hP.memLp 0).aestronglyMeasurable.aemeasurable, pow_zero,
        mul_one] at h
      exact (variance_nonneg _ _).trans h
    rw [variance_sum' fun t _ => hP.memLp t]
    refine (Finset.sum_le_sum fun s hs =>
      sum_covariance_le hP hv hρ0 hρ1 (Finset.mem_range.1 hs)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hset : {ω | c ≤ |averagePrice P T ω - p|} =
      {ω | T * c ≤ |(∑ t ∈ Finset.range T, P t) ω -
        ∫ ω, (∑ t ∈ Finset.range T, P t) ω ∂μ|} := by
    ext ω
    have h : (∑ t ∈ Finset.range T, P t) ω - T * p = T * (averagePrice P T ω - p) := by
      rw [averagePrice, Finset.sum_apply]
      field_simp
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmean, h, abs_mul, abs_of_pos hT0,
      mul_le_mul_iff_of_pos_left hT0]
  rw [hset]
  refine (meas_ge_le_variance_div_sq hsum (mul_pos hT0 hc)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ T * longRunVariance v ρ / (T * c) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = _ := by field_simp

/-- **Theorem 37:** the screen's reading of the average price is rarely far from the true one. -/
theorem screen_error_le (hP : IsNoisyPrice μ P p v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) (hg : pN < pM) (hc : 0 < c) :
    μ {ω | c ≤ |markupScreen (averagePrice P T ω) pN pM - markupScreen p pN pM|} ≤
      ENNReal.ofReal (longRunVariance v ρ / (T * (c * (pM - pN)) ^ 2)) := by
  have hg0 := sub_pos.2 hg
  refine le_of_eq_of_le (congrArg μ ?_) (averagePrice_error_le hP hρ0 hρ1 hT (mul_pos hc hg0))
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, markupScreen, markupScreen, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos hg0, le_div_iff₀ hg0]

/-- How often a threshold of one half flags firms at the Nash price. -/
theorem false_alarm_le (hP : IsNoisyPrice μ P pN v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) (hg : pN < pM) :
    μ {ω | 1 / 2 < markupScreen (averagePrice P T ω) pN pM} ≤
      ENNReal.ofReal (4 * longRunVariance v ρ / (T * (pM - pN) ^ 2)) := by
  have h := screen_error_le hP hρ0 hρ1 hT hg (half_pos one_pos)
  rw [screen_nash_zero] at h
  refine (measure_mono fun ω hω => ?_).trans (h.trans_eq (congrArg _ (by field_simp; norm_num)))
  rw [Set.mem_ofPred_eq, sub_zero]
  exact (le_of_lt hω).trans (le_abs_self _)

/-- How often a threshold of one half misses firms at the monopoly price. -/
theorem missed_cartel_le (hP : IsNoisyPrice μ P pM v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) (hg : pN < pM) :
    μ {ω | markupScreen (averagePrice P T ω) pN pM ≤ 1 / 2} ≤
      ENNReal.ofReal (4 * longRunVariance v ρ / (T * (pM - pN) ^ 2)) := by
  have h := screen_error_le hP hρ0 hρ1 hT hg (half_pos one_pos)
  rw [show markupScreen pM pN pM = 1 from div_self (sub_pos.2 hg).ne'] at h
  refine (measure_mono fun ω hω => ?_).trans (h.trans_eq (congrArg _ (by field_simp; norm_num)))
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_sub_comm]
  exact (by linarith : (1 : ℝ) / 2 ≤ 1 - markupScreen (averagePrice P T ω) pN pM).trans
    (le_abs_self _)

/-- With at least `4 * longRunVariance v ρ / (ε * (pM - pN) ^ 2)` periods, both errors have a chance
of at most `ε`. Here `P` are the prices of firms that compete, and `Q` those of firms that
collude. -/
theorem enough_periods {Q : ℕ → Ω → ℝ} (hP : IsNoisyPrice μ P pN v ρ)
    (hQ : IsNoisyPrice μ Q pM v ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hT : 0 < T) (hg : pN < pM) (hε : 0 < ε)
    (h : 4 * longRunVariance v ρ / (ε * (pM - pN) ^ 2) ≤ T) :
    μ {ω | 1 / 2 < markupScreen (averagePrice P T ω) pN pM} ≤ ENNReal.ofReal ε ∧
      μ {ω | markupScreen (averagePrice Q T ω) pN pM ≤ 1 / 2} ≤ ENNReal.ofReal ε := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hg0 : 0 < (pM - pN) ^ 2 := pow_pos (sub_pos.2 hg) 2
  have hle : 4 * longRunVariance v ρ / (T * (pM - pN) ^ 2) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hε hg0)] at h
    rw [div_le_iff₀ (mul_pos hT0 hg0)]
    linarith
  exact ⟨(false_alarm_le hP hρ0 hρ1 hT hg).trans (ENNReal.ofReal_le_ofReal hle),
    (missed_cartel_le hQ hρ0 hρ1 hT hg).trans (ENNReal.ofReal_le_ofReal hle)⟩

end Leancollusion
