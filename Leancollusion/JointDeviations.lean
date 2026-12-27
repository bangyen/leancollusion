/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.UnequalCosts
import Mathlib.Tactic

/-!
# When several firms move together

The total profit of a set of firms with equal costs, and when they cannot raise it by changing their
quantities together. Only their total output matters, so they act like one firm.

## Theorems

* `sum_payoff`: the total profit of a set of firms.
* `sum_of_deviation`: total output after a set of firms changes its own.
* `no_joint_gain_iff`: when a set of firms cannot gain by moving together.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k : ℝ}

/-- A set of firms earns the margin on its total output. -/
theorem sum_payoff (D : Finset (Fin n)) (q : Fin n → {q : ℝ // 0 ≤ q}) :
    ∑ i ∈ D, (game n a b k).payoff i q =
      (∑ i ∈ D, (q i).val) * (a - b * ∑ j, (q j).val - k) := by
  rw [Finset.sum_mul]
  rfl

/-- When a set of firms `D` moves, total output changes by as much as its own. -/
theorem sum_of_deviation {D : Finset (Fin n)} {q r : Fin n → {q : ℝ // 0 ≤ q}}
    (h : ∀ i ∉ D, r i = q i) :
    ∑ i, (r i).val = ∑ i, (q i).val - ∑ i ∈ D, (q i).val + ∑ i ∈ D, (r i).val := by
  rw [← Finset.sum_add_sum_compl D, ← Finset.sum_add_sum_compl D (fun i => (q i).val),
    Finset.sum_congr rfl fun i hi => congrArg Subtype.val (h i (Finset.mem_compl.1 hi))]
  ring

/-- A set of firms cannot gain by moving together iff its total output is the best one. -/
theorem no_joint_gain_iff (hb : 0 < b) {D : Finset (Fin n)} (hD : D.Nonempty)
    (q : Fin n → {q : ℝ // 0 ≤ q}) :
    (∀ r : Fin n → {q : ℝ // 0 ≤ q}, (∀ i ∉ D, r i = q i) →
      ∑ i ∈ D, (game n a b k).payoff i r ≤ ∑ i ∈ D, (game n a b k).payoff i q) ↔
      b * ∑ i ∈ D, (q i).val = max 0 (a - k - b * ∑ i, (q i).val) := by
  rw [← best_output_iff hb (Finset.sum_nonneg fun i _ => (q i).property)]
  constructor
  · intro h x hx
    -- One member produces `x` and the others nothing.
    obtain ⟨d, hd⟩ := hD
    let r : Fin n → {q : ℝ // 0 ≤ q} := fun i =>
      if i ∈ D then if i = d then ⟨x, hx⟩ else ⟨0, le_rfl⟩ else q i
    have hr : ∀ i ∉ D, r i = q i := fun i hi => ite_eq_right hi
    have hsum : ∑ i ∈ D, (r i).val = x := by
      rw [Finset.sum_eq_single_of_mem d hd fun i hi hid => ?_]
      · simp only [r, hd, ite_true]
      · simp only [r, hi, hid, ite_true, ite_false]
    have h := h r hr
    rw [sum_payoff, sum_payoff, sum_of_deviation hr, hsum] at h
    linarith
  · intro h r hr
    have h := h _ (Finset.sum_nonneg fun i (_ : i ∈ D) => (r i).property)
    rw [sum_payoff, sum_payoff, sum_of_deviation hr]
    linarith

end Leancollusion
