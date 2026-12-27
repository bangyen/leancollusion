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

An authority sees prices with random noise and averages `T` of them. The noise is independent
between any two periods, has mean zero, and its variance is at most `v`. This file bounds how often
the markup screen is then wrong.

With a threshold of one half, the chance of flagging firms at the Nash price is at most
`4 * v / (T * g ^ 2)`, where `g` is the gap between the monopoly and Nash prices. The chance of
missing firms at the monopoly price has the same bound. So more periods make random errors rare, but
they do nothing about the errors in Theorem 35, which are the same in every period.

The bounds come from Chebyshev's inequality. They hold for any distribution of the noise and are
often far from tight. The firms are assumed to keep the same true price throughout, and the
authority to know the true Nash and monopoly prices.

## Definitions

* `averagePrice`: the mean of the first `T` observed prices.
* `IsNoisyPrice`: observed prices with independent noise around a true price.

## Theorems

* `averagePrice_error_le`: how often the average is far from the true price.
* `screen_error_le`: how often the screen is far from its true reading.
* `false_alarm_le`: how often firms at the Nash price are flagged.
* `missed_cartel_le`: how often firms at the monopoly price are not flagged.
* `enough_periods`: how many periods make both errors rare.
-/

@[expose] public section

namespace Leancollusion

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : ℕ → Ω → ℝ} {T : ℕ} {p pN pM v c ε : ℝ}

/-- The mean of the first `T` observed prices. -/
noncomputable def averagePrice (P : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range T, P t ω) / T

/-- The observed prices `P` have mean `p` and variance at most `v`, and any two are independent. -/
structure IsNoisyPrice (μ : Measure Ω) (P : ℕ → Ω → ℝ) (p v : ℝ) : Prop where
  /-- Each price has a finite variance. -/
  memLp : ∀ t, MemLp (P t) 2 μ
  /-- The noise has mean zero. -/
  mean : ∀ t, ∫ ω, P t ω ∂μ = p
  /-- The noise has a bounded variance. -/
  variance_le : ∀ t, variance (P t) μ ≤ v
  /-- Prices in different periods are independent. -/
  indep : Pairwise fun s t => IndepFun (P s) (P t) μ

/-- The average of `T` prices is rarely far from the true one. -/
theorem averagePrice_error_le (hP : IsNoisyPrice μ P p v) (hT : 0 < T) (hc : 0 < c) :
    μ {ω | c ≤ |averagePrice P T ω - p|} ≤ ENNReal.ofReal (v / (T * c ^ 2)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : MemLp (∑ t ∈ Finset.range T, P t) 2 μ :=
    memLp_finsetSum' _ fun t _ => hP.memLp t
  have hmean : ∫ ω, (∑ t ∈ Finset.range T, P t) ω ∂μ = T * p := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun t _ => (hP.memLp t).integrable one_le_two]
    simp only [hP.mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvar : variance (∑ t ∈ Finset.range T, P t) μ ≤ T * v := by
    rw [IndepFun.variance_sum (fun t _ => hP.memLp t) fun s _ t _ hst => hP.indep hst]
    refine (Finset.sum_le_sum fun t _ => hP.variance_le t).trans_eq ?_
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
  calc _ ≤ T * v / (T * c) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = _ := by field_simp

/-- **Theorem 37:** the screen's reading of the average price is rarely far from the true one. -/
theorem screen_error_le (hP : IsNoisyPrice μ P p v) (hT : 0 < T) (hg : pN < pM) (hc : 0 < c) :
    μ {ω | c ≤ |markupScreen (averagePrice P T ω) pN pM - markupScreen p pN pM|} ≤
      ENNReal.ofReal (v / (T * (c * (pM - pN)) ^ 2)) := by
  have hg0 := sub_pos.2 hg
  refine le_of_eq_of_le (congrArg μ ?_) (averagePrice_error_le hP hT (mul_pos hc hg0))
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, markupScreen, markupScreen, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos hg0, le_div_iff₀ hg0]

/-- How often a threshold of one half flags firms at the Nash price. -/
theorem false_alarm_le (hP : IsNoisyPrice μ P pN v) (hT : 0 < T) (hg : pN < pM) :
    μ {ω | 1 / 2 < markupScreen (averagePrice P T ω) pN pM} ≤
      ENNReal.ofReal (4 * v / (T * (pM - pN) ^ 2)) := by
  have h := screen_error_le hP hT hg (half_pos one_pos)
  rw [screen_nash_zero] at h
  refine (measure_mono fun ω hω => ?_).trans (h.trans_eq (congrArg _ (by field_simp; norm_num)))
  rw [Set.mem_ofPred_eq, sub_zero]
  exact (le_of_lt hω).trans (le_abs_self _)

/-- How often a threshold of one half misses firms at the monopoly price. -/
theorem missed_cartel_le (hP : IsNoisyPrice μ P pM v) (hT : 0 < T) (hg : pN < pM) :
    μ {ω | markupScreen (averagePrice P T ω) pN pM ≤ 1 / 2} ≤
      ENNReal.ofReal (4 * v / (T * (pM - pN) ^ 2)) := by
  have h := screen_error_le hP hT hg (half_pos one_pos)
  rw [show markupScreen pM pN pM = 1 from div_self (sub_pos.2 hg).ne'] at h
  refine (measure_mono fun ω hω => ?_).trans (h.trans_eq (congrArg _ (by field_simp; norm_num)))
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_sub_comm]
  exact (by linarith : (1 : ℝ) / 2 ≤ 1 - markupScreen (averagePrice P T ω) pN pM).trans
    (le_abs_self _)

/-- With at least `4 * v / (ε * (pM - pN) ^ 2)` periods, both errors have a chance of at most `ε`.
Here `P` are the prices of firms that compete, and `Q` those of firms that collude. -/
theorem enough_periods {Q : ℕ → Ω → ℝ} (hP : IsNoisyPrice μ P pN v) (hQ : IsNoisyPrice μ Q pM v)
    (hT : 0 < T) (hg : pN < pM) (hε : 0 < ε) (h : 4 * v / (ε * (pM - pN) ^ 2) ≤ T) :
    μ {ω | 1 / 2 < markupScreen (averagePrice P T ω) pN pM} ≤ ENNReal.ofReal ε ∧
      μ {ω | markupScreen (averagePrice Q T ω) pN pM ≤ 1 / 2} ≤ ENNReal.ofReal ε := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hg0 : 0 < (pM - pN) ^ 2 := pow_pos (sub_pos.2 hg) 2
  have hle : 4 * v / (T * (pM - pN) ^ 2) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hε hg0)] at h
    rw [div_le_iff₀ (mul_pos hT0 hg0)]
    linarith
  exact ⟨(false_alarm_le hP hT hg).trans (ENNReal.ofReal_le_ofReal hle),
    (missed_cartel_le hQ hT hg).trans (ENNReal.ofReal_le_ofReal hle)⟩

end Leancollusion
