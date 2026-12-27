/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.GrimTrigger
public import Leancollusion.OneShot
public import Leancollusion.UnequalCosts
import Mathlib.Tactic

/-!
# Theorem 21: which outputs firms with different costs can sustain

Firms may have different marginal costs and agree on any outputs, the same in every period. If
threats need not be credible, an agreement can be sustained iff no firm gains by one period of its
best deviation followed by zero forever. There is one inequality for each firm, so an agreement
fails as soon as one firm wants to leave it.

The threat is to flood the market forever, possibly at a negative price, since prices are not
truncated at zero.

## Definitions

* `bestDeviationProfit`: the most that a firm can earn in one period while its rivals keep to the
  agreement.

## Theorems

* `unequal_deviation_le`: no deviation earns more.
* `sustainable_iff`: the agreements that some Nash equilibrium of the repeated game sustains.
-/

@[expose] public section

namespace Leancollusion

variable {n : ℕ} {a b δ : ℝ} {k : Fin n → ℝ}

/-- The most that firm `i` can earn in one period while its rivals produce their part of `q`. -/
noncomputable def bestDeviationProfit (a b : ℝ) (k : Fin n → ℝ) (q : Fin n → {q : ℝ // 0 ≤ q})
    (i : Fin n) : ℝ :=
  max 0 (a - k i - b * (∑ j, (q j).val - (q i).val)) ^ 2 / (4 * b)

/-- No deviation earns firm `i` more than `bestDeviationProfit`. -/
theorem unequal_deviation_le (hb : 0 < b) (q : Fin n → {q : ℝ // 0 ≤ q}) (i : Fin n)
    (x : {q : ℝ // 0 ≤ q}) :
    (unequalGame n a b k).payoff i (Function.update q i x) ≤ bestDeviationProfit a b k q i := by
  rw [unequal_payoff_update, bestDeviationProfit, le_div_iff₀ (by linarith)]
  set M := a - k i - b * (∑ j, (q j).val - (q i).val) with hM
  have hle := mul_le_mul_of_nonneg_left (le_max_right 0 M) (mul_nonneg hb.le x.property)
  linarith [sq_nonneg (max 0 M - 2 * b * x.val)]

/-- **Theorem 21:** with at least two firms, some Nash equilibrium of the repeated game has the
firms produce `q` in every period iff no firm gains by its best deviation followed by zero
forever. -/
theorem sustainable_iff (hb : 0 < b) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (q : Fin n → {q : ℝ // 0 ≤ q}) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsRepeatedNash (unequalGame n a b k) δ σ ∧ ∀ t, play σ [] t = q) ↔
        ∀ i, (1 - δ) * bestDeviationProfit a b k q i ≤ (unequalGame n a b k).payoff i q := by
  constructor
  · rintro ⟨σ, hσ, hplay⟩ i
    set M := a - k i - b * (∑ j, (q j).val - (q i).val) with hM
    have hzero : ∀ r : Fin n → {q : ℝ // 0 ≤ q}, r i = ⟨0, le_rfl⟩ →
        0 ≤ (unequalGame n a b k).payoff i r := by
      intro r hr
      change 0 ≤ (r i).val * _
      rw [hr, zero_mul]
    have hle := secure_le_value hδ0 hδ1 hσ hzero
      ⟨max 0 M / (2 * b), div_nonneg (le_max_left _ _) (by linarith)⟩
    have hstart : (fun j => σ j []) = q := hplay 0
    rw [hstart, value_of_constant hδ0 hδ1 hplay, mul_zero, add_zero, unequal_payoff_update] at hle
    have hbest : max 0 M / (2 * b) * (a - b * (∑ j, (q j).val - (q i).val + max 0 M / (2 * b)) -
        k i) = bestDeviationProfit a b k q i := by
      have hmax : max 0 M * M = max 0 M ^ 2 := by
        rcases max_cases 0 M with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> ring
      have hprice : a - b * (∑ j, (q j).val - (q i).val + max 0 M / (2 * b)) - k i =
          M - b * (max 0 M / (2 * b)) := by
        rw [hM]
        ring
      have hsquare : max 0 M / (2 * b) * (M - b * (max 0 M / (2 * b))) =
          (2 * (max 0 M * M) - max 0 M ^ 2) / (4 * b) := by
        field_simp
        ring
      rw [hprice, hsquare, hmax, bestDeviationProfit, ← hM]
      ring
    rw [← hbest]
    exact EReal.coe_le_coe_iff.mp hle
  · intro h
    -- Threaten to flood the market by more than any firm could bear.
    have hx0 : 0 ≤ (∑ j, |a - k j|) / b :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb.le
    refine ⟨grimTrigger q fun _ => ⟨(∑ j, |a - k j|) / b, hx0⟩,
      grimTrigger_isRepeatedNash _ hδ0 hδ1 (v := fun _ => 0) (fun i x => ?_) (fun i x => ?_),
      play_grimTrigger _ _⟩
    · rw [unequal_payoff_update]
      refine mul_nonpos_of_nonneg_of_nonpos x.property ?_
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hflood : a - k i ≤ b * ((∑ j, |a - k j|) / b) := by
        rw [mul_div_cancel₀ _ hb.ne']
        exact (le_abs_self _).trans
          (Finset.single_le_sum (f := fun j => |a - k j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_nonneg hb.le x.property,
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n - 2) hb.le) hx0]
    · rw [mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (unequal_deviation_le hb q i x)
        (sub_nonneg.mpr hδ1.le)).trans (h i)

end Leancollusion
