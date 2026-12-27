/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.ScreenCap
import Mathlib.Tactic

/-!
# Total output and total value

What subgame perfection says about the firms taken together, when they may produce different
quantities and change them over time.

## Definitions

* `totalOutput`: the firms' total output after a history.

## Theorems

* `total_value_le`: that bound in units of `(a - k) ^ 2 / b`.
* `sum_deviation_payoff`: total profit from the same deviation by each firm in turn.
* `exists_real_value`: in equilibrium every value is a real number.
* `value_succ`: a firm's value from today's profit and tomorrow's value.
* `sum_value_eq`: total value is the value of the stream of total profits.
* `sum_value_le`: a bound on total value from a bound on total profit.
* `deviation_le_of_bound`: a no-cheating condition in total output.
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- The firms' total output right after `h`, when they follow `σ`. -/
def totalOutput (σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) : ℝ := ∑ j, (σ j h).val

/-- If each firm in turn switches to `y`, their profits add up to an expression in total output. -/
theorem sum_deviation_payoff (hn : 0 < n) (q : Fin n → {q : ℝ // 0 ≤ q}) (y : {q : ℝ // 0 ≤ q}) :
    ∑ i, (game n a b k).payoff i (Function.update q i y) =
      n * (y.val * (a - k - ((n : ℝ) - 1) * b * ((∑ j, (q j).val) / n) - b * y.val)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hterm : ∀ i, (game n a b k).payoff i (Function.update q i y) =
      y.val * (a - k - b * ∑ j, (q j).val - b * y.val) + y.val * b * (q i).val := by
    intro i
    rw [game_payoff_update, profit_update]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- In a subgame-perfect equilibrium every value is a real number. -/
theorem exists_real_value (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) (i : Fin n) :
    ∃ v : ℝ, value (game n a b k) δ σ h i = v := by
  set K := monopolyQuantity a b k * (a - b * monopolyQuantity a b k - k)
  have hle : value (game n a b k) δ σ h i ≤ (K : ℝ) := by
    refine averagePayoff_le (u := fun t => (game n a b k).payoff i (play σ h t)) (w := fun _ => K)
      (m := K) hδ0 hδ1 (fun t => ?_) (fun _ => le_rfl)
    have hpay : (game n a b k).payoff i (play σ h t) ≤ K := payoff_le hb _ _
    linarith [mul_le_mul_of_nonneg_left hpay (sub_nonneg.mpr hδ1.le)]
  exact ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (value_nonneg hδ0 hδ1 hσ h i))).symm⟩

/-- A firm's value is today's profit and its value from tomorrow on, weighted by `1 - δ` and `δ`. -/
theorem value_succ (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) (i : Fin n) {v : ℝ}
    (hv : value (game n a b k) δ σ ((fun j => σ j h) :: h) i = v) :
    value (game n a b k) δ σ h i =
      ((1 - δ) * (game n a b k).payoff i (fun j => σ j h) + δ * v : ℝ) := by
  have hnext := tendsto_value (a := a) (k := k) hb hδ0 hδ1 σ ((fun j => σ j h) :: h) i
  rw [hv] at hnext
  have hlim := ((EReal.tendsto_coe.mp hnext).const_mul δ).const_add
    ((1 - δ) * (game n a b k).payoff i fun j => σ j h)
  refine tendsto_nhds_unique (tendsto_value hb hδ0 hδ1 σ h i) ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  refine EReal.tendsto_coe.mpr (hlim.congr fun T => ?_)
  have hplay : ∀ t, play σ h (t + 1) = play σ ((fun j => σ j h) :: h) t := fun t =>
    (List.cons.inj (historyAfter_succ σ h (t + 1))).1
  have hterm : ∀ t, δ ^ (t + 1) * (game n a b k).payoff i (play σ h (t + 1)) =
      δ * (δ ^ t * (game n a b k).payoff i (play σ ((fun j => σ j h) :: h) t)) := by
    intro t
    rw [hplay]
    ring
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, pow_zero,
    one_mul]
  change _ = (1 - δ) * (_ + (game n a b k).payoff i fun j => σ j h)
  ring

/-- The firms' values add up to the value of the stream of total profits. -/
theorem sum_value_eq (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) {v : Fin n → ℝ}
    (hv : ∀ i, value (game n a b k) δ σ h i = v i) :
    averagePayoff δ (fun t => totalOutput σ (historyAfter σ h t) *
      (a - b * totalOutput σ (historyAfter σ h t) - k)) = (∑ i, v i : ℝ) := by
  have hlim : ∀ i, Tendsto (fun T => (1 - δ) * ∑ t ∈ Finset.range T,
      δ ^ t * (game n a b k).payoff i (play σ h t)) atTop (nhds (v i)) := by
    intro i
    have ht := tendsto_value (a := a) (k := k) hb hδ0 hδ1 σ h i
    rw [hv i] at ht
    exact EReal.tendsto_coe.mp ht
  have hsum := EReal.tendsto_coe.mpr (tendsto_finsetSum Finset.univ fun i _ => hlim i)
  have hprofit : ∀ t, ∑ i, (game n a b k).payoff i (play σ h t) =
      totalOutput σ (historyAfter σ h t) *
        (a - b * totalOutput σ (historyAfter σ h t) - k) := by
    intro t
    change ∑ i, (σ i (historyAfter σ h t)).val *
      (a - b * ∑ j, (σ j (historyAfter σ h t)).val - k) = _
    rw [← Finset.sum_mul]
    rfl
  refine (hsum.congr fun T => ?_).limsup_eq
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, hprofit]

/-- If total profit is at most `B` in every period, the values add up to at most today's total
profit and then `B`. -/
theorem sum_value_le (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i} {B : ℝ}
    (hB : ∀ h, totalOutput σ h * (a - b * totalOutput σ h - k) ≤ B)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) {v : Fin n → ℝ}
    (hv : ∀ i, value (game n a b k) δ σ h i = v i) :
    ∑ i, v i ≤ (1 - δ) * (totalOutput σ h * (a - b * totalOutput σ h - k)) + δ * B := by
  refine EReal.coe_le_coe_iff.mp ((sum_value_eq hb hδ0 hδ1 h hv).ge.trans ?_)
  exact averagePayoff_le_of_le hδ0 hδ1 fun t => hB (historyAfter σ h (t + 1))

/-- Total value is at most today's total profit followed by the monopoly profit, in units of
`(a - k) ^ 2 / b`. Here `x` is total output in units of `(a - k) / b`. -/
theorem total_value_le (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) {x : ℝ}
    (hx : x = totalOutput σ h * b / (a - k)) {w : Fin n → ℝ}
    (hw : ∀ j, value (game n a b k) δ σ h j = w j) :
    ∑ j, w j ≤ (a - k) ^ 2 / b * ((1 - δ) * (x * (1 - x)) + δ * (1 / 4)) := by
  have hm' : a - k ≠ 0 := (sub_pos.mpr hk).ne'
  refine (sum_value_le hb hδ0 hδ1 (fun g => monopoly_optimal hb (totalOutput σ g)) h hw).trans
    (le_of_eq ?_)
  rw [hx]
  unfold monopolyQuantity
  field_simp
  ring

/-- After any history, the best common deviation earns the firms at most `B` in total. -/
theorem deviation_le_of_bound (hb : 0 < b) (hn : 0 < n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) {B : ℝ}
    (hB : ∀ h, totalOutput σ h * (a - b * totalOutput σ h - k) ≤ B)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q})
    (hR : 0 ≤ bestReply n a b k (totalOutput σ h / n)) :
    n * ((1 - δ) * (b * bestReply n a b k (totalOutput σ h / n) ^ 2)) ≤ B := by
  choose v hv using fun i => exists_real_value hb hδ0 hδ1 hσ h i
  refine le_trans ?_ ((sum_value_le hb hδ0 hδ1 hB h hv).trans (by
    linarith [mul_le_mul_of_nonneg_left (hB h) (sub_nonneg.mpr hδ1.le)]))
  have hdev : ∀ i, (1 - δ) * (game n a b k).payoff i
      (Function.update (fun j => σ j h) i ⟨_, hR⟩) ≤ v i := by
    intro i
    have hle := oneShot_le_value _ hδ0 hσ (fun h => value_nonneg hδ0 hδ1 hσ h i) h ⟨_, hR⟩
    rw [hv i, mul_zero, add_zero] at hle
    exact EReal.coe_le_coe_iff.mp hle
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => hdev i)
  rw [← Finset.mul_sum, sum_deviation_payoff hn]
  have hdef : a - k - ((n : ℝ) - 1) * b * (totalOutput σ h / n) =
      2 * b * bestReply n a b k (totalOutput σ h / n) := by
    unfold bestReply
    field_simp
  change _ = (1 - δ) * (n * (bestReply n a b k (totalOutput σ h / n) *
    (a - k - ((n : ℝ) - 1) * b * (totalOutput σ h / n) -
      b * bestReply n a b k (totalOutput σ h / n))))
  rw [hdef]
  ring

end Leancollusion
