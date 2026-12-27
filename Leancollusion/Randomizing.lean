/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.CournotNash
import Mathlib.Tactic

/-!
# Theorem 23: randomizing never happens in the one-period game

Suppose each firm draws its quantity from a lottery with finitely many outcomes, independently of
the others. Profit is strictly concave in a firm's own quantity, so producing the mean for sure
always beats a real lottery. So in equilibrium no firm randomizes, and by Theorem 1 every firm
produces the Nash quantity.

This is about a single period. It does not rule out that randomizing helps in the repeated game.

## Definitions

* `Lottery`: finitely many quantities with their probabilities.
* `mean`, `meanSq`: the mean of a lottery and of its square.
* `expectedProfit`: a firm's expected profit when all firms draw independently.
* `IsLotteryNash`: no firm gains by switching to any fixed quantity.

## Theorems

* `sum_prod_mul`: the mean of a function of one firm's draw.
* `sum_prod_mul_mul`: the mean of a product of functions of two firms' draws.
* `expectedProfit_eq`: expected profit depends only on the means and on the firm's own `meanSq`.
* `lottery_isNash_iff`: in equilibrium every draw is the Nash quantity.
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
theorem sum_prod_mul (L : Fin n → Lottery m) (i : Fin n) (f : Fin m → ℝ) :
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
theorem sum_prod_mul_mul (L : Fin n → Lottery m) {i l : Fin n} (hil : l ≠ i) (f g : Fin m → ℝ) :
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

/-- No firm gains by producing any fixed quantity in place of its lottery. -/
def IsLotteryNash (a b k : ℝ) (L : Fin n → Lottery m) : Prop :=
  ∀ (i : Fin n) (x : {q : ℝ // 0 ≤ q}),
    x.val * (a - k - b * ∑ j ∈ Finset.univ.erase i, (L j).mean) - b * x.val ^ 2 ≤
      expectedProfit a b k L i

/-- **Theorem 23:** firms that may randomize are in equilibrium iff every quantity that any of them
might draw is the Nash quantity. -/
theorem lottery_isNash_iff (hb : 0 < b) (hk : k ≤ a) (L : Fin n → Lottery m) :
    IsLotteryNash a b k L ↔ ∀ i s, 0 < (L i).prob s →
      (L i).quantity s = symmetricProfile n a b k hb hk i := by
  have hmean0 : ∀ i, 0 ≤ (L i).mean := fun i =>
    Finset.sum_nonneg fun s _ => mul_nonneg ((L i).prob_nonneg s) ((L i).quantity s).property
  have hvar : ∀ i (c : ℝ), ∑ s, (L i).prob s * (((L i).quantity s).val - c) ^ 2 =
      (L i).meanSq - 2 * c * (L i).mean + c ^ 2 := by
    intro i c
    have hterm : ∀ s, (L i).prob s * (((L i).quantity s).val - c) ^ 2 =
        (L i).prob s * ((L i).quantity s).val ^ 2 -
          2 * c * ((L i).prob s * ((L i).quantity s).val) + c ^ 2 * (L i).prob s := fun s => by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (L i).prob_sum, mul_one]
    rfl
  have hfixed : ∀ i (c : ℝ), (∀ s, 0 < (L i).prob s → ((L i).quantity s).val = c) →
      (L i).mean = c ∧ (L i).meanSq = c ^ 2 := by
    intro i c hc
    have hall : ∀ (f : ℝ → ℝ) s, (L i).prob s * f ((L i).quantity s).val = f c * (L i).prob s := by
      intro f s
      rcases ((L i).prob_nonneg s).eq_or_lt with h | h
      · rw [← h, zero_mul, mul_zero]
      · rw [hc s h, mul_comm]
    constructor
    · refine (Finset.sum_congr rfl fun s _ => hall (fun y => y) s).trans ?_
      rw [← Finset.mul_sum, (L i).prob_sum, mul_one]
    · refine (Finset.sum_congr rfl fun s _ => hall (fun y => y ^ 2) s).trans ?_
      rw [← Finset.mul_sum, (L i).prob_sum, mul_one]
  have hpure : ∀ (q : Fin n → {q : ℝ // 0 ≤ q}) (i : Fin n) (x : {q : ℝ // 0 ≤ q}),
      (game n a b k).payoff i (Function.update q i x) =
        x.val * (a - k - b * ∑ j ∈ Finset.univ.erase i, (q j).val) - b * x.val ^ 2 := by
    intro q i x
    rw [game_payoff_update, profit_update, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  constructor
  · intro hL
    -- Producing the mean for sure shows that no lottery has any spread.
    have hspread : ∀ i, (L i).meanSq ≤ (L i).mean ^ 2 := by
      intro i
      have h := hL i ⟨(L i).mean, hmean0 i⟩
      rw [expectedProfit_eq] at h
      exact le_of_mul_le_mul_left (by linarith) hb
    have hdraw : ∀ i s, 0 < (L i).prob s → ((L i).quantity s).val = (L i).mean := by
      intro i s hs
      have hzero : ∑ s, (L i).prob s * (((L i).quantity s).val - (L i).mean) ^ 2 = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun s _ =>
          mul_nonneg ((L i).prob_nonneg s) (sq_nonneg _))
        rw [hvar]
        linarith [hspread i]
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
        mul_nonneg ((L i).prob_nonneg s) (sq_nonneg _)).1 hzero s (Finset.mem_univ s)
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp hs0).resolve_left hs.ne'))
    -- So the means are a Nash equilibrium, and Theorem 1 applies.
    have hnash : (game n a b k).IsNash fun i => ⟨(L i).mean, hmean0 i⟩ := by
      rw [StrategicGame.isNash_iff]
      intro i x
      have h := hL i x
      rw [expectedProfit_eq, (hfixed i _ (hdraw i)).2] at h
      have hself := hpure (fun i => ⟨(L i).mean, hmean0 i⟩) i ⟨(L i).mean, hmean0 i⟩
      rw [Function.update_eq_self i fun i => (⟨(L i).mean, hmean0 i⟩ : {q : ℝ // 0 ≤ q})] at hself
      rw [hpure, hself]
      exact h
    intro i s hs
    rw [← (cournotNash_iff hb hk _).1 hnash]
    exact Subtype.ext (hdraw i s hs)
  · intro h i x
    have hval : ∀ j, (L j).mean = symmetricQuantity n a b k ∧
        (L j).meanSq = symmetricQuantity n a b k ^ 2 := fun j =>
      hfixed j _ fun s hs => congrArg Subtype.val (h j s hs)
    have hnash := (StrategicGame.isNash_iff _ _).1 (symmetricProfile_isNash n a b k hb hk) i x
    rw [← Function.update_eq_self i (symmetricProfile n a b k hb hk), Function.update_idem, hpure,
      hpure] at hnash
    rw [expectedProfit_eq, (hval i).2, (hval i).1, Finset.sum_congr rfl fun j _ => (hval j).1]
    exact hnash

end Leancollusion
