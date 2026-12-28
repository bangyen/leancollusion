/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.CournotNash
public import Leancollusion.OneShot

/-!
# Theorem 18: collusion unravels with a known last period

The same game is played for a fixed number of periods that everyone knows. If the stage game has
only one Nash equilibrium, then the only subgame-perfect play is that equilibrium in every period,
whatever the discount factor. In the last period there is no future to protect, so firms play the
stage-game equilibrium. Then the period before it has no future to protect either, and so on.

By Theorem 1 the Cournot game has only one Nash equilibrium. So the collusion in the other files
needs a game with no known end.

The general statement is the well-known case of a single stage-game equilibrium. Benoit and Krishna
(1985) study games with several, where cooperation can survive. That is not covered.

## Definitions

* `finiteValue`: a player's discounted payoff over the remaining periods.
* `finiteSubgame`: the game in strategies that starts after a history.
* `IsFiniteSubgamePerfect`: a Nash equilibrium of every subgame.

## Theorems

* `isFiniteSubgamePerfect_iff`: the only subgame-perfect play, for any stage game with one Nash
  equilibrium.
* `game_isFiniteSubgamePerfect_iff`: in the Cournot game firms always play the Nash equilibrium.

## References

* Jean-Pierre Benoit and Vijay Krishna (1985), *Finitely Repeated Games*, Econometrica 53(4),
  905–922. [DOI: 10.2307/1912660](https://doi.org/10.2307/1912660).
-/

@[expose] public section

namespace Leancollusion

open Finset MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ} {T : ℕ}

/-- Player `i`'s discounted payoff from the periods after `h`, when `T` are played in all. -/
def finiteValue (G : StrategicGame ι A ℝ) (δ : ℝ) (T : ℕ) (σ : ∀ i, RepeatedStrategy A i)
    (h : History A) (i : ι) : ℝ :=
  ∑ t ∈ range (T - h.length), δ ^ t * G.payoff i (play σ h t)

/-- The game that starts after `h`, when `T` periods are played in all. -/
def finiteSubgame (G : StrategicGame ι A ℝ) (δ : ℝ) (T : ℕ) (h : History A) :
    StrategicGame ι (RepeatedStrategy A) ℝ where
  payoff i σ := finiteValue G δ T σ h i

/-- With `T` periods in all, the strategies are a Nash equilibrium of every subgame. -/
def IsFiniteSubgamePerfect [DecidableEq ι] (G : StrategicGame ι A ℝ) (δ : ℝ) (T : ℕ)
    (σ : ∀ i, RepeatedStrategy A i) : Prop :=
  ∀ h : History A, (finiteSubgame G δ T h).IsNash σ

/-- If the stage game has a single Nash equilibrium `p`, strategies are subgame perfect over a known
number of periods iff they play `p` after every history. -/
theorem isFiniteSubgamePerfect_iff [DecidableEq ι] {G : StrategicGame ι A ℝ} (hδ : 0 ≤ δ)
    {p : ∀ i, A i} (hp : ∀ a, G.IsNash a ↔ a = p) {σ : ∀ i, RepeatedStrategy A i} :
    IsFiniteSubgamePerfect G δ T σ ↔ ∀ h : History A, h.length < T → (fun i => σ i h) = p := by
  classical
  constructor
  · intro hσ
    -- Induction on the number of periods left.
    have key : ∀ (r : ℕ) (h : History A), h.length + r + 1 = T → (fun i => σ i h) = p := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro h hr
        have hafter : ∀ (g : ∀ i, A i) (t : ℕ), t < r → play σ (g :: h) t = p := by
          intro g t ht
          refine ih (r - 1 - t) (by omega) _ ?_
          rw [length_historyAfter, List.length_cons]
          omega
        rw [← hp, StrategicGame.isNash_iff]
        intro i x
        have hle := (StrategicGame.isNash_iff _ _).1 (hσ h) i fun h' => if h' = h then x else σ i h'
        have hhist := historyAfter_oneShot σ h i x
        change finiteValue _ _ _ _ _ _ ≤ finiteValue _ _ _ _ _ _ at hle
        rw [finiteValue, finiteValue, show T - h.length = r + 1 by omega, sum_range_succ',
          sum_range_succ', pow_zero, one_mul, one_mul] at hle
        have hsame : ∀ t ∈ range r, δ ^ (t + 1) * G.payoff i (play (Function.update σ i
            fun h' => if h' = h then x else σ i h') h (t + 1)) =
              δ ^ (t + 1) * G.payoff i (play σ h (t + 1)) := by
          intro t ht
          have h1 : play (Function.update σ i fun h' => if h' = h then x else σ i h') h (t + 1) =
              play σ (Function.update (fun j => σ j h) i x :: h) t :=
            (List.cons.inj (hhist (t + 1))).1
          have h3 : play σ h (t + 1) = play σ ((fun j => σ j h) :: h) t :=
            (List.cons.inj (historyAfter_succ σ h (t + 1))).1
          rw [h1, h3, hafter _ t (mem_range.mp ht), hafter _ t (mem_range.mp ht)]
        rw [sum_congr rfl hsame] at hle
        have hfirst : play (Function.update σ i fun h' => if h' = h then x else σ i h') h 0 =
            Function.update (fun j => σ j h) i x := (List.cons.inj (hhist 0)).1
        rw [hfirst] at hle
        exact le_of_add_le_add_left hle
    exact fun h hh => key (T - h.length - 1) h (by omega)
  · intro hσ h
    refine (StrategicGame.isNash_iff _ _).2 fun i τ => ?_
    change finiteValue _ _ _ _ _ _ ≤ finiteValue _ _ _ _ _ _
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ t)
    have hlen : ∀ ρ : ∀ i, RepeatedStrategy A i, (historyAfter ρ h t).length < T := by
      intro ρ
      rw [length_historyAfter]
      have := mem_range.mp ht
      omega
    have hdev : play (Function.update σ i τ) h t =
        Function.update p i (τ (historyAfter (Function.update σ i τ) h t)) := by
      rw [← hσ _ (hlen (Function.update σ i τ))]
      funext j
      change Function.update σ i τ j _ = _
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hplay : play σ h t = p := hσ _ (hlen σ)
    rw [hdev, hplay]
    exact (StrategicGame.isNash_iff G p).1 ((hp p).2 rfl) i _

/-- **Theorem 18:** with a known last period, firms in the Cournot game play the Nash equilibrium in
every period, whatever the discount factor. -/
theorem game_isFiniteSubgamePerfect_iff {n : ℕ} {a b k : ℝ} (hb : 0 < b) (hk : k ≤ a) (hδ : 0 ≤ δ)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i} :
    IsFiniteSubgamePerfect (game n a b k) δ T σ ↔
      ∀ h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}, h.length < T →
        (fun i => σ i h) = symmetricProfile n a b k hb hk :=
  isFiniteSubgamePerfect_iff hδ (game_isNash_iff hb hk)

end Leancollusion
