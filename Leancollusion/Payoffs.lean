/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.Basic
import Mathlib.Tactic

/-!
# Profits when most firms do the same

Profits in the linear Cournot game when every firm produces the same quantity, when one firm then
departs, and when one firm is singled out for punishment.

## Definitions

* `uniformProfile`: every firm produces the same quantity.
* `bestReply`: a firm's best quantity when each rival produces `q`.
* `scaled`: a quantity in units of `(a - k) / b`.

## Theorems

* `uniform_payoff`: each firm's profit at a common quantity.
* `uniform_deviation_gap`: how far a deviation falls short of the best one.
* `uniform_deviation_le`: so no deviation earns more than the best reply.
* `uniform_bestReply`: and the best reply earns exactly that.
* `reply_le`: a bound on a firm's profit, given its rivals' total output.
* `cheater_payoff`: the profit of a firm whose rivals all produce the same quantity.
* `other_payoff`: the profit of any other firm.
* `other_eq_update`: a punishment, written as a choice by one of the other firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k : ℝ}

/-- Every firm produces `q`. -/
def uniformProfile (n : ℕ) (q : {q : ℝ // 0 ≤ q}) : Fin n → {q : ℝ // 0 ≤ q} := fun _ => q

/-- A firm's best quantity when each of its rivals produces `q`. -/
noncomputable def bestReply (n : ℕ) (a b k q : ℝ) : ℝ := (a - k - ((n : ℝ) - 1) * b * q) / (2 * b)

/-- The quantity `c * (a - k) / b`. -/
noncomputable def scaled (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) (c : ℝ) (hc : 0 ≤ c) :
    {q : ℝ // 0 ≤ q} :=
  ⟨c * ((a - k) / b), mul_nonneg hc (div_nonneg (sub_nonneg.mpr hk) hb.le)⟩

/-- Each firm's profit when every firm produces `q`. -/
theorem uniform_payoff (q : {q : ℝ // 0 ≤ q}) (i : Fin n) :
    (game n a b k).payoff i (uniformProfile n q) = q.val * (a - b * (n * q.val) - k) := by
  change q.val * (a - b * ∑ _j : Fin n, q.val - k) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- How far a deviation to `x` falls short of the best one, which earns `b * bestReply ^ 2`. -/
theorem uniform_deviation_gap (hb : 0 < b) (q x : {q : ℝ // 0 ≤ q}) (i : Fin n) :
    b * bestReply n a b k q.val ^ 2 -
        (game n a b k).payoff i (Function.update (uniformProfile n q) i x) =
      b * (x.val - bestReply n a b k q.val) ^ 2 := by
  have hR : 2 * b * bestReply n a b k q.val = a - k - ((n : ℝ) - 1) * b * q.val := by
    unfold bestReply
    field_simp
  rw [game_payoff_update, profit_update]
  simp only [uniformProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination x.val * hR

/-- No deviation from a common quantity earns more than the best reply. -/
theorem uniform_deviation_le (hb : 0 < b) (q x : {q : ℝ // 0 ≤ q}) (i : Fin n) :
    (game n a b k).payoff i (Function.update (uniformProfile n q) i x) ≤
      b * bestReply n a b k q.val ^ 2 :=
  sub_nonneg.mp (uniform_deviation_gap hb q x i ▸ mul_nonneg hb.le (sq_nonneg _))

/-- The best reply earns exactly that, if it is feasible. -/
theorem uniform_bestReply (hb : 0 < b) (q : {q : ℝ // 0 ≤ q}) (i : Fin n)
    (hR : 0 ≤ bestReply n a b k q.val) :
    (game n a b k).payoff i (Function.update (uniformProfile n q) i ⟨_, hR⟩) =
      b * bestReply n a b k q.val ^ 2 := by
  have hgap := uniform_deviation_gap (a := a) (k := k) hb q ⟨_, hR⟩ i
  rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hgap
  exact hgap.symm

/-- When a firm's rivals produce `s * (a - k) / b` in total, no quantity earns it more than its best
reply does. -/
theorem reply_le (hb : 0 < b) (s x : ℝ) :
    x * (a - b * (s * ((a - k) / b) + x) - k) ≤ (a - k) ^ 2 / b * ((1 - s) ^ 2 / 4) := by
  have hgap : (a - k) ^ 2 / b * ((1 - s) ^ 2 / 4) - x * (a - b * (s * ((a - k) / b) + x) - k) =
      b * (x - (1 - s) * (a - k) / (2 * b)) ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (hgap ▸ mul_nonneg hb.le (sq_nonneg _))

/-- Firm `i`'s profit when it produces `x` and every rival produces `r`. -/
theorem cheater_payoff (r x : {q : ℝ // 0 ≤ q}) (i : Fin n) :
    (game n a b k).payoff i (Function.update (uniformProfile n r) i x) =
      x.val * (a - b * (((n : ℝ) - 1) * r.val + x.val) - k) := by
  rw [game_payoff_update, profit_update]
  simp only [uniformProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Firm `j`'s profit when it produces `x`, firm `i` produces `l`, and the rest produce `r`. -/
theorem other_payoff (r l x : {q : ℝ // 0 ≤ q}) {i j : Fin n} (hij : j ≠ i) :
    (game n a b k).payoff j (Function.update (Function.update (uniformProfile n r) i l) j x) =
      x.val * (a - b * (((n : ℝ) - 2) * r.val + l.val + x.val) - k) := by
  have hval : (fun m => (Function.update (uniformProfile n r) i l m).val) =
      Function.update (fun _ => r.val) i l.val :=
    funext (Function.apply_update (fun _ (y : {q : ℝ // 0 ≤ q}) => y.val) (uniformProfile n r) i l)
  have hsum : ∑ m, Function.update (fun _ : Fin n => r.val) i l.val m =
      ((n : ℝ) - 1) * r.val + l.val := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub i.pos, Nat.cast_one]
    ring
  have hj : (uniformProfile n r j).val = r.val := rfl
  rw [game_payoff_update, profit_update, hval, hsum, Function.update_of_ne hij, hj]
  ring

/-- In a punishment of firm `i`, every other firm produces the common quantity. -/
theorem other_eq_update (r l : {q : ℝ // 0 ≤ q}) {i j : Fin n} (hij : j ≠ i) :
    Function.update (uniformProfile n r) i l =
      Function.update (Function.update (uniformProfile n r) i l) j r := by
  have hj : Function.update (uniformProfile n r) i l j = r := Function.update_of_ne hij _ _
  conv_lhs => rw [← Function.update_eq_self j (Function.update (uniformProfile n r) i l), hj]

end Leancollusion
