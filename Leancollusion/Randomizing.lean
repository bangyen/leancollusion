/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.CournotNash
public import Leancollusion.Lottery
import Mathlib.Tactic

/-!
# Theorem 23: randomizing never happens in the one-period game

Suppose each firm draws its quantity from a lottery with finitely many outcomes, independently of
the others. Profit is strictly concave in a firm's own quantity, so producing the mean for sure
always beats a real lottery. So in equilibrium no firm randomizes, and by Theorem 1 every firm
produces the Nash quantity.

This is about a single period. It does not rule out that randomizing helps in the repeated game.

## Theorems

* `lottery_isNash_iff`: in equilibrium every draw is the Nash quantity.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n m : ℕ} {a b k : ℝ}

/-- **Theorem 23:** firms that may randomize are in equilibrium iff every quantity that any of them
might draw is the Nash quantity. -/
theorem lottery_isNash_iff (hb : 0 < b) (hk : k ≤ a) (L : Fin n → Lottery m) :
    (lotteryGame n m a b k).IsNash L ↔ ∀ i s, 0 < (L i).prob s →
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
    have hdev : ∀ (i : Fin n) (x : {q : ℝ // 0 ≤ q}),
        x.val * (a - k - b * ∑ j ∈ Finset.univ.erase i, (L j).mean) - b * x.val ^ 2 ≤
          expectedProfit a b k L i := by
      intro i x
      have h := (StrategicGame.isNash_iff _ _).1 hL i ((L i).sure x)
      have hmean : ((L i).sure x).mean = x.val := by
        change ∑ s, (L i).prob s * x.val = _
        rw [← Finset.sum_mul, (L i).prob_sum, one_mul]
      have hmeanSq : ((L i).sure x).meanSq = x.val ^ 2 := by
        change ∑ s, (L i).prob s * x.val ^ 2 = _
        rw [← Finset.sum_mul, (L i).prob_sum, one_mul]
      rw [lottery_payoff_update, hmean, hmeanSq] at h
      exact h
    have hspread : ∀ i, (L i).meanSq ≤ (L i).mean ^ 2 := by
      intro i
      have h := hdev i ⟨(L i).mean, hmean0 i⟩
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
      have h := hdev i x
      rw [expectedProfit_eq, (hfixed i _ (hdraw i)).2] at h
      have hself := hpure (fun i => ⟨(L i).mean, hmean0 i⟩) i ⟨(L i).mean, hmean0 i⟩
      rw [Function.update_eq_self i fun i => (⟨(L i).mean, hmean0 i⟩ : {q : ℝ // 0 ≤ q})] at hself
      rw [hpure, hself]
      exact h
    intro i s hs
    rw [← (cournotNash_iff hb hk _).1 hnash]
    exact Subtype.ext (hdraw i s hs)
  · intro h
    refine (StrategicGame.isNash_iff _ _).2 fun i M => ?_
    have hval : ∀ j, (L j).mean = symmetricQuantity n a b k ∧
        (L j).meanSq = symmetricQuantity n a b k ^ 2 := fun j =>
      hfixed j _ fun s hs => congrArg Subtype.val (h j s hs)
    have hM0 : 0 ≤ M.mean :=
      Finset.sum_nonneg fun s _ => mul_nonneg (M.prob_nonneg s) (M.quantity s).property
    have hnash := (StrategicGame.isNash_iff _ _).1 (symmetricProfile_isNash n a b k hb hk) i
      ⟨M.mean, hM0⟩
    rw [← Function.update_eq_self i (symmetricProfile n a b k hb hk), Function.update_idem, hpure,
      hpure] at hnash
    change M.mean * (a - k - b * ∑ _j ∈ Finset.univ.erase i, symmetricQuantity n a b k) -
      b * M.mean ^ 2 ≤ symmetricQuantity n a b k * (a - k - b *
        ∑ _j ∈ Finset.univ.erase i, symmetricQuantity n a b k) - b * symmetricQuantity n a b k ^ 2
          at hnash
    rw [lottery_payoff_update]
    change _ ≤ expectedProfit a b k L i
    rw [expectedProfit_eq, (hval i).2, (hval i).1, Finset.sum_congr rfl fun j _ => (hval j).1]
    refine le_trans ?_ hnash
    linarith [mul_le_mul_of_nonneg_left (sq_mean_le M) hb.le]

end Leancollusion
