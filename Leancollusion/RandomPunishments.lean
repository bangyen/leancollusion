/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.EmptyThreats
import Mathlib.Tactic

/-!
# Theorem 25: random punishments do not lower the limit

Firms may now let their strategies depend on a random draw, with finitely many outcomes. The draw
may be common to all firms or not, so this covers mixed and correlated strategies with finitely many
outcomes. They still share the monopoly output for sure as long as nobody departs, but what follows
a departure may be random.

The limit of Theorem 6 is unchanged. A firm that cheats once and then shuts down earns the same
whatever the draw, so no random punishment can deter it better than a sure one.

This is for Nash equilibria of the repeated game. It does not cover firms that randomize while they
collude, and it does not say whether random but credible punishments help two to four firms.

## Definitions

* `expectedStream`: a player's expected payoff in each period.
* `IsRandomNash`: no player gains by switching to a strategy that ignores the draw.

## Theorems

* `random_collusion_iff`: the threshold is the one of Theorem 17.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {Ω : Type*} [Fintype Ω] {δ : ℝ}

/-- Player `i`'s expected payoff in period `t`, when strategies `σ s` are used with probability
`w s`. -/
def expectedStream (G : StrategicGame ι A ℝ) (w : Ω → ℝ) (σ : Ω → ∀ i, RepeatedStrategy A i)
    (i : ι) (t : ℕ) : ℝ := ∑ s, w s * G.payoff i (play (σ s) [] t)

/-- No player gains by switching to any strategy that does not depend on the draw. A player that
knows part of the draw could do more, so this is a weak requirement, and a limit that holds for it
holds for stronger ones. -/
def IsRandomNash [DecidableEq ι] (G : StrategicGame ι A ℝ) (δ : ℝ) (w : Ω → ℝ)
    (σ : Ω → ∀ i, RepeatedStrategy A i) : Prop :=
  ∀ (i : ι) (τ : RepeatedStrategy A i),
    averagePayoff δ (expectedStream G w (fun s => Function.update (σ s) i τ) i) ≤
      averagePayoff δ (expectedStream G w σ i)

/-- **Theorem 25:** with at least two firms, some random strategies share the monopoly output for
sure in every period of a Nash equilibrium iff `((n - 1) / (n + 1)) ^ 2 ≤ δ`. -/
theorem random_collusion_iff {n : ℕ} {a b k : ℝ} (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {w : Ω → ℝ} (hw : ∑ s, w s = 1) :
    (∃ σ : Ω → ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsRandomNash (game n a b k) δ w σ ∧
        ∀ s t, play (σ s) [] t = collusiveProfile n a b k hb hk.le) ↔ leastDiscount n ≤ δ := by
  -- A payoff that is the same for every draw is also the expected payoff.
  have hconst : ∀ {u : Ω → ℝ} {v : ℝ}, (∀ s, u s = v) → ∑ s, w s * u s = v := by
    intro u v hu
    simp only [hu, ← Finset.sum_mul, hw, one_mul]
  constructor
  · rintro ⟨σ, hσ, hplay⟩
    rw [leastDiscount_le_iff hb hk (by omega)]
    let i : Fin n := ⟨0, by omega⟩
    let y : {q : ℝ // 0 ≤ q} := ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩
    -- Deviate as well as possible once, then shut down.
    let τ : RepeatedStrategy (fun _ : Fin n => {q : ℝ // 0 ≤ q}) i :=
      fun h => if h = [] then y else ⟨0, le_rfl⟩
    have hfirst : ∀ s, (game n a b k).payoff i (play (Function.update (σ s) i τ) [] 0) =
        deviationProfit n a b k := by
      intro s
      rw [← deviationProfit_eq hb hk.le i, ← hplay s 0]
      congr 1
      funext j
      change Function.update (σ s) i τ j [] = _
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact ite_eq_left rfl
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        rfl
    have hlater : ∀ s t,
        (game n a b k).payoff i (play (Function.update (σ s) i τ) [] (t + 1)) = 0 := by
      refine fun s t => shutdown_payoff _ i ?_
      change Function.update (σ s) i τ i _ = _
      rw [Function.update_self]
      exact ite_eq_right (List.cons_ne_nil _ _)
    have hpath : ∀ t, expectedStream (game n a b k) w σ i t = collusiveProfit n a b k := fun t =>
      hconst fun s => by rw [hplay, collusiveProfit_eq]
    have hle := hσ i τ
    rw [averagePayoff_eq hδ0 hδ1 (hconst hfirst) fun t => hconst fun s => hlater s t,
      averagePayoff_eq hδ0 hδ1 (hpath 0) fun t => hpath (t + 1)] at hle
    linarith [EReal.coe_le_coe_iff.mp hle]
  · intro h
    obtain ⟨σ, hσ, hplay⟩ := (collusion_isRepeatedNash_iff hb hk hn hδ0 hδ1).2 h
    refine ⟨fun _ => σ, fun i τ => ?_, fun _ => hplay⟩
    have hsame : ∀ ρ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
        expectedStream (game n a b k) w (fun _ => ρ) i =
          fun t => (game n a b k).payoff i (play ρ [] t) :=
      fun ρ => funext fun t => hconst fun _ => rfl
    rw [hsame, hsame]
    exact hσ i τ

end Leancollusion
