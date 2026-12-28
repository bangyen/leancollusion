/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Leancollusion.EmptyThreats
import Leancollusion.TotalOutput
import Mathlib.Tactic
public import Leancollusion.OptimalPunishment

/-!
# Theorem 25: randomizing does not lower the limit

One random draw with finitely many outcomes is made before the game starts. Each firm's strategy may
depend on it, both while they collude and after a departure. Different firms may see different parts
of the draw. They may also split the market unequally, in a way that varies with the draw and over
time. Tossing a new coin in every period without end needs infinitely many outcomes, and is not
covered.

If together they earn the monopoly profit in every period, the limit of Theorem 6 still applies. A
firm that cheats once and then shuts down gets nothing later, whatever the draw. And what all firms
could gain by cheating, added up, depends only on total output.

A deviation here may not depend on the draw. So `IsRandomNash` is weaker than Nash equilibrium, and
is in effect a coarse correlated equilibrium. The limit holds all the more for stronger notions, and
an ordinary Nash equilibrium reaches it. The file does not say whether random but credible
punishments help two to four firms.

## Definitions

* `expectedStream`: a player's expected payoff in each period.
* `randomProblem`: the equilibrium problem where players switch to such strategies.
* `IsRandomNash`: no player gains by switching to a strategy that ignores the draw.

## Theorems

* `isRandomNash_iff`: the equilibrium condition as inequalities.
* `leastDiscount_le_of_isRandomNash`: the limit holds for random strategies.
* `exists_isRandomNash_iff`: and it is exact.
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {Ω : Type*} [Fintype Ω] {δ : ℝ}

/-- Player `i`'s expected payoff in period `t`, when strategies `σ s` are used with probability
`w s`. -/
def expectedStream (G : StrategicGame ι A ℝ) (w : Ω → ℝ) (σ : Ω → ∀ i, RepeatedStrategy A i)
    (i : ι) (t : ℕ) : ℝ := ∑ s, w s * G.payoff i (play (σ s) [] t)

/-- If `f` is `c` for every draw that can happen, its mean is `c`. -/
private theorem mean_eq_of_const {w : Ω → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hw : ∑ s, w s = 1) {f : Ω → ℝ}
    {c : ℝ} (hf : ∀ s, 0 < w s → f s = c) : ∑ s, w s * f s = c := by
  have hterm : ∀ s, w s * f s = w s * c := by
    intro s
    rcases (hw0 s).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [hf s h]
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.sum_mul, hw, one_mul]

/-- Random strategies as an equilibrium problem, where a player may switch to any strategy that does
not depend on the draw. -/
noncomputable def randomProblem [DecidableEq ι] (G : StrategicGame ι A ℝ) (δ : ℝ) (w : Ω → ℝ) :
    EquilibriumProblem ι (Ω → ∀ i, RepeatedStrategy A i) EReal :=
  .ofDeviation (fun i σ σ' => ∃ τ, σ' = fun s => Function.update (σ s) i τ)
    fun i σ => averagePayoff δ (expectedStream G w σ i)

/-- No player gains by switching to a strategy that ignores the draw. A player that knows part of
the draw could do more, so this is a weak requirement, and a limit that holds for it holds for
stronger ones. -/
def IsRandomNash [DecidableEq ι] (G : StrategicGame ι A ℝ) (δ : ℝ) (w : Ω → ℝ)
    (σ : Ω → ∀ i, RepeatedStrategy A i) : Prop :=
  (randomProblem G δ w).IsEquilibrium σ

/-- The equilibrium condition as inequalities between values. -/
theorem isRandomNash_iff [DecidableEq ι] {G : StrategicGame ι A ℝ} {w : Ω → ℝ}
    {σ : Ω → ∀ i, RepeatedStrategy A i} : IsRandomNash G δ w σ ↔
      ∀ (i : ι) (τ : RepeatedStrategy A i),
        averagePayoff δ (expectedStream G w (fun s => Function.update (σ s) i τ) i) ≤
          averagePayoff δ (expectedStream G w σ i) :=
  ⟨fun h i τ => h.deviation_le i _ ⟨τ, rfl⟩,
    fun h => ⟨trivial, fun i _ ⟨τ, hτ⟩ => hτ ▸ h i τ⟩⟩

/-- A stream that is bounded above and worth at least a real number has a real value, and its
discounted averages converge to it. -/
private theorem random_value_real {u : ℕ → ℝ} {l M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hu : ∀ t, u t ≤ M)
    (hl : (l : EReal) ≤ averagePayoff δ u) :
    ∃ v : ℝ, l ≤ v ∧
      Tendsto (fun T => (1 - δ) * ∑ t ∈ Finset.range T, δ ^ t * u t) atTop (nhds v) := by
  have hle : averagePayoff δ u ≤ (M : ℝ) :=
    averagePayoff_le (w := fun _ => M) (m := M) hδ0 hδ1
      (fun t => by linarith [mul_le_mul_of_nonneg_left (hu t) (sub_nonneg.mpr hδ1.le)])
      fun _ => le_rfl
  have hv := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) hle)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot l) hl)
  have hlim := tendsto_averagePayoff hδ0 hδ1 hu
  rw [← hv] at hl hlim
  exact ⟨_, EReal.coe_le_coe_iff.mp hl, EReal.tendsto_coe.mp hlim⟩

/-- **Theorem 25, lower bound:** if firms that may randomize always earn the monopoly profit between
them, in a Nash equilibrium of the repeated game, then `δ` is at least the limit of Theorem 6. -/
theorem leastDiscount_le_of_isRandomNash {n : ℕ} {a b k : ℝ} (hb : 0 < b) (hk : k < a) (hn : 0 < n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {w : Ω → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hw : ∑ s, w s = 1)
    {σ : Ω → ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsRandomNash (game n a b k) δ w σ)
    (hplay : ∀ s, 0 < w s → ∀ t, ∑ i, (game n a b k).payoff i (play (σ s) [] t) =
      n * collusiveProfit n a b k) : leastDiscount n ≤ δ := by
  rw [leastDiscount_le_iff hb hk hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set y : {q : ℝ // 0 ≤ q} := ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩
  -- What firm `i` expects from departing to `y` in the first period.
  set e : Fin n → ℝ := fun i =>
    ∑ s, w s * (game n a b k).payoff i (Function.update (play (σ s) [] 0) i y) with he
  have hlow : ∀ i, (((1 - δ) * e i : ℝ) : EReal) ≤
      averagePayoff δ (expectedStream (game n a b k) w σ i) := by
    intro i
    let τ : RepeatedStrategy (fun _ : Fin n => {q : ℝ // 0 ≤ q}) i :=
      fun h => if h = [] then y else ⟨0, le_rfl⟩
    refine le_trans (le_of_eq ?_) (isRandomNash_iff.1 hσ i τ)
    have hfirst : ∀ s, play (Function.update (σ s) i τ) [] 0 =
        Function.update (play (σ s) [] 0) i y := by
      intro s
      funext j
      change Function.update (σ s) i τ j [] = _
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact ite_eq_left rfl
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        rfl
    have hlater : ∀ t, expectedStream (game n a b k) w
        (fun s => Function.update (σ s) i τ) i (t + 1) = 0 := by
      refine fun t => Finset.sum_eq_zero fun s _ => ?_
      rw [shutdown_payoff _ i ?_, mul_zero]
      change Function.update (σ s) i τ i _ = _
      rw [Function.update_self]
      exact ite_eq_right (List.cons_ne_nil _ _)
    rw [averagePayoff_eq hδ0 hδ1 (d := e i) (by simp only [expectedStream, hfirst, he]) hlater,
      mul_zero, add_zero]
  have hbdd : ∀ i t, expectedStream (game n a b k) w σ i t ≤
      monopolyQuantity a b k * (a - b * monopolyQuantity a b k - k) := by
    intro i t
    refine (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (payoff_le hb (play (σ s) [] t) i) (hw0 s)).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, hw, one_mul]
  choose v hv hlim using fun i => random_value_real hδ0 hδ1 (hbdd i) (hlow i)
  -- Together the firms are worth the monopoly profit.
  have htotal : ∑ i, v i = n * collusiveProfit n a b k := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ => hlim i
    have hpow := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_sub 1).mul_const
      (n * collusiveProfit n a b k)
    rw [sub_zero, one_mul] at hpow
    refine tendsto_nhds_unique hsum (hpow.congr fun T => ?_)
    have hperiod : ∀ t, ∑ i, expectedStream (game n a b k) w σ i t =
        n * collusiveProfit n a b k := by
      intro t
      simp only [expectedStream]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      exact mean_eq_of_const hw0 hw fun s hs => hplay s hs t
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, hperiod, ← Finset.sum_mul]
    linear_combination -(n * collusiveProfit n a b k) * geom_sum_mul_neg δ T
  -- Total output is then the monopoly output, which fixes the gains from cheating.
  have hgain : ∑ i, e i = n * deviationProfit n a b k := by
    have hdraw : ∀ s, 0 < w s → ∑ i, (game n a b k).payoff i
        (Function.update (play (σ s) [] 0) i y) = n * deviationProfit n a b k := by
      intro s hs
      have hQ : ∑ j, (play (σ s) [] 0 j).val = monopolyQuantity a b k := by
        have h1 : (∑ j, (play (σ s) [] 0 j).val) * (a - b * ∑ j, (play (σ s) [] 0 j).val - k) =
            n * collusiveProfit n a b k := by
          rw [← hplay s hs 0, Finset.sum_mul]
          rfl
        have h2 : b * (∑ j, (play (σ s) [] 0 j).val - monopolyQuantity a b k) ^ 2 = 0 := by
          have h3 : n * collusiveProfit n a b k = b * monopolyQuantity a b k ^ 2 := by
            unfold collusiveProfit monopolyQuantity
            field_simp
            ring
          have h4 : a - k = 2 * b * monopolyQuantity a b k := by
            unfold monopolyQuantity
            field_simp
          linear_combination -h1 - h3 + (∑ j, (play (σ s) [] 0 j).val) * h4
        exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
          ((mul_eq_zero.mp h2).resolve_left hb.ne'))
      have hy : y.val = deviationQuantity n a b k := rfl
      rw [sum_deviation_payoff hn, hQ, hy]
      unfold deviationQuantity monopolyQuantity deviationProfit
      field_simp
      ring
    change ∑ i, ∑ s, w s * (game n a b k).payoff i
      (Function.update (play (σ s) [] 0) i y) = _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact mean_eq_of_const hw0 hw hdraw
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hv i
  rw [← Finset.mul_sum, hgain, htotal] at hsum
  exact le_of_mul_le_mul_left (by linarith) hn0

/-- **Theorem 25:** with at least two firms, some random strategies always earn the monopoly profit
in a Nash equilibrium of the repeated game iff `((n - 1) / (n + 1)) ^ 2 ≤ δ`. -/
theorem exists_isRandomNash_iff {n : ℕ} {a b k : ℝ} (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {w : Ω → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hw : ∑ s, w s = 1) :
    (∃ σ : Ω → ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsRandomNash (game n a b k) δ w σ ∧ ∀ s, 0 < w s → ∀ t,
        ∑ i, (game n a b k).payoff i (play (σ s) [] t) = n * collusiveProfit n a b k) ↔
          leastDiscount n ≤ δ := by
  refine ⟨fun ⟨_, hσ, hplay⟩ =>
    leastDiscount_le_of_isRandomNash hb hk (by omega) hδ0 hδ1 hw0 hw hσ hplay, fun h => ?_⟩
  obtain ⟨σ, hσ, hplay⟩ := (collusion_isNashSustainable_iff hb hk hn hδ0 hδ1).2 h
  refine ⟨fun _ => σ, isRandomNash_iff.2 fun i τ => ?_, fun _ _ t => ?_⟩
  · have hsame : ∀ ρ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
        expectedStream (game n a b k) w (fun _ => ρ) i =
          fun t => (game n a b k).payoff i (play ρ [] t) := by
      intro ρ
      funext t
      rw [expectedStream, ← Finset.sum_mul, hw, one_mul]
    rw [hsame, hsame]
    exact isRepeatedNash_iff.1 hσ i τ
  · simp only [hplay, collusiveProfit_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]

end Leancollusion
