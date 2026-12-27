/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.Basic
import Mathlib.Tactic

/-!
# Lotteries over quantities

Each firm draws its quantity from a lottery with finitely many outcomes, independently of the
others. This file finds a firm's expected profit, which depends only on the means of all lotteries
and on the spread of its own.

MathEconLib has a type of finite distributions, `FinDist`. It is not used here because it gives
deprecation warnings with the pinned Mathlib, and this project's CI allows none.

## Definitions

* `Lottery`: finitely many quantities with their probabilities.
* `mean`, `meanSq`: the mean of a lottery and of its square.
* `expectedProfit`: a firm's expected profit when all firms draw independently.
* `lotteryGame`: the one-period game where firms choose lotteries.
* `Lottery.sure`: a lottery that always draws the same quantity.

## Theorems

* `expectedProfit_eq`: expected profit depends only on the means and on the firm's own `meanSq`.
* `lottery_sq_dist`: the mean squared distance from a point.
* `sq_mean_le`: a lottery's spread is not negative.
* `lottery_payoff_update`: expected profit after one firm changes its lottery.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n m : ℕ} {a b k : ℝ}

/-- A lottery over `m` quantities. -/
structure Lottery (m : ℕ) where
  /-- The quantities that may be drawn. -/
  quantity : Fin m → {q : ℝ // 0 ≤ q}
  /-- Their probabilities. -/
  prob : Fin m → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ s, 0 ≤ prob s
  /-- Probabilities add up to one. -/
  prob_sum : ∑ s, prob s = 1

/-- The mean quantity. -/
def Lottery.mean (L : Lottery m) : ℝ := ∑ s, L.prob s * (L.quantity s).val

/-- The mean of the squared quantity. -/
def Lottery.meanSq (L : Lottery m) : ℝ := ∑ s, L.prob s * (L.quantity s).val ^ 2

/-- Firm `i`'s expected profit when every firm draws independently from its lottery. -/
def expectedProfit (a b k : ℝ) (L : Fin n → Lottery m) (i : Fin n) : ℝ :=
  ∑ s : Fin n → Fin m, (∏ j, (L j).prob (s j)) *
    (game n a b k).payoff i fun j => (L j).quantity (s j)

/-- The mean of `f` of firm `i`'s draw. -/
private theorem sum_prod_mul (L : Fin n → Lottery m) (i : Fin n) (f : Fin m → ℝ) :
    ∑ s : Fin n → Fin m, (∏ j, (L j).prob (s j)) * f (s i) = ∑ t, (L i).prob t * f t := by
  classical
  have hterm : ∀ s : Fin n → Fin m, (∏ j, (L j).prob (s j)) * f (s i) =
      ∏ j, (L j).prob (s j) * if j = i then f (s j) else 1 := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun j => f (s j),
      ite_eq_left (Finset.mem_univ i)]
  simp only [hterm]
  rw [← Fintype.prod_sum fun j t => (L j).prob t * if j = i then f t else 1,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one fun j hj => ?_, mul_one]
  · simp only [ite_true]
  · simp only [ite_eq_right (Finset.ne_of_mem_erase hj), mul_one, (L j).prob_sum]

/-- Independent draws: the mean of a product is the product of the means. -/
private theorem sum_prod_mul_mul (L : Fin n → Lottery m) {i l : Fin n} (hil : l ≠ i)
    (f g : Fin m → ℝ) :
    ∑ s : Fin n → Fin m, (∏ j, (L j).prob (s j)) * (f (s i) * g (s l)) =
      (∑ t, (L i).prob t * f t) * ∑ t, (L l).prob t * g t := by
  classical
  have hterm : ∀ s : Fin n → Fin m, (∏ j, (L j).prob (s j)) * (f (s i) * g (s l)) =
      ∏ j, (L j).prob (s j) * ((if j = i then f (s j) else 1) * if j = l then g (s j) else 1) := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ i fun j => f (s j),
      Finset.prod_ite_eq' Finset.univ l fun j => g (s j), ite_eq_left (Finset.mem_univ i),
      ite_eq_left (Finset.mem_univ l)]
  simp only [hterm]
  rw [← Fintype.prod_sum fun j t => (L j).prob t *
      ((if j = i then f t else 1) * if j = l then g t else 1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hil, Finset.mem_univ l⟩),
    Finset.prod_eq_one fun j hj => ?_, mul_one]
  · simp only [ite_true, ite_eq_right hil, ite_eq_right hil.symm, one_mul, mul_one]
  · have hjl := Finset.ne_of_mem_erase hj
    have hji := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    simp only [ite_eq_right hji, ite_eq_right hjl, mul_one, (L j).prob_sum]

/-- Expected profit in terms of the means and the firm's own `meanSq`. -/
theorem expectedProfit_eq (L : Fin n → Lottery m) (i : Fin n) :
    expectedProfit a b k L i =
      (L i).mean * (a - k - b * ∑ j ∈ Finset.univ.erase i, (L j).mean) - b * (L i).meanSq := by
  have hterm : ∀ s : Fin n → Fin m, (∏ j, (L j).prob (s j)) *
      (game n a b k).payoff i (fun j => (L j).quantity (s j)) =
        (a - k) * ((∏ j, (L j).prob (s j)) * ((L i).quantity (s i)).val) -
          b * ((∏ j, (L j).prob (s j)) * ((L i).quantity (s i)).val ^ 2) -
            b * ∑ l ∈ Finset.univ.erase i, (∏ j, (L j).prob (s j)) *
              (((L i).quantity (s i)).val * ((L l).quantity (s l)).val) := by
    intro s
    change _ * (((L i).quantity (s i)).val *
      (a - b * ∑ j, ((L j).quantity (s j)).val - k)) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcross : ∑ s : Fin n → Fin m, ∑ l ∈ Finset.univ.erase i, (∏ j, (L j).prob (s j)) *
      (((L i).quantity (s i)).val * ((L l).quantity (s l)).val) =
        ∑ l ∈ Finset.univ.erase i, (L i).mean * (L l).mean := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l hl => sum_prod_mul_mul L (Finset.ne_of_mem_erase hl)
      (fun t => ((L i).quantity t).val) fun t => ((L l).quantity t).val
  rw [expectedProfit, Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcross,
    sum_prod_mul L i fun t => ((L i).quantity t).val,
    sum_prod_mul L i fun t => ((L i).quantity t).val ^ 2, ← Finset.mul_sum]
  change (a - k) * (L i).mean - b * (L i).meanSq - _ = _
  ring

/-- The one-period game where firms choose lotteries. -/
def lotteryGame (n m : ℕ) (a b k : ℝ) : StrategicGame (Fin n) (fun _ => Lottery m) ℝ where
  payoff i L := expectedProfit a b k L i

/-- The lottery that draws `x` for sure, with as many outcomes as `L`. -/
def Lottery.sure (L : Lottery m) (x : {q : ℝ // 0 ≤ q}) : Lottery m where
  quantity := fun _ => x
  prob := L.prob
  prob_nonneg := L.prob_nonneg
  prob_sum := L.prob_sum

/-- The mean squared distance of a lottery from `c`. -/
theorem lottery_sq_dist (L : Lottery m) (c : ℝ) :
    ∑ s, L.prob s * ((L.quantity s).val - c) ^ 2 = L.meanSq - 2 * c * L.mean + c ^ 2 := by
  have hterm : ∀ s, L.prob s * ((L.quantity s).val - c) ^ 2 =
      L.prob s * (L.quantity s).val ^ 2 - 2 * c * (L.prob s * (L.quantity s).val) +
        c ^ 2 * L.prob s := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, L.prob_sum, mul_one]
  rfl

/-- A lottery's mean square is at least the square of its mean. -/
theorem sq_mean_le (L : Lottery m) : L.mean ^ 2 ≤ L.meanSq := by
  have h : 0 ≤ ∑ s, L.prob s * ((L.quantity s).val - L.mean) ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (L.prob_nonneg s) (sq_nonneg _)
  rw [lottery_sq_dist] at h
  linarith

/-- Firm `i`'s expected profit after it alone switches to the lottery `M`. -/
theorem lottery_payoff_update (L : Fin n → Lottery m) (i : Fin n) (M : Lottery m) :
    (lotteryGame n m a b k).payoff i (Function.update L i M) =
      M.mean * (a - k - b * ∑ j ∈ Finset.univ.erase i, (L j).mean) - b * M.meanSq := by
  change expectedProfit a b k _ i = _
  rw [expectedProfit_eq, Function.update_self]
  congr 4
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end Leancollusion
