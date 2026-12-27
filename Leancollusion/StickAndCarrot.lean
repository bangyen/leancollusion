/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.RepeatedGame
import Mathlib.Tactic

/-!
# Stick-and-carrot strategies in a general repeated game

Everyone plays the target profile `c`. After any departure, everyone plays the harsh profile `s` for
one period and then returns to `c`. Departing from the punishment restarts it, so players go along
with `s` because `c` follows.

As with grim trigger, the proof follows a deviator period by period, and needs neither finitely many
actions nor bounded payoffs.

From Abreu (1986) this takes the form of the strategies. That they are optimal among symmetric
punishments is proved for the linear Cournot game in `Leancollusion.SymmetricPunishment`.

## Definitions

* `IsOnTrack`: the last period's play was the prescribed one.
* `prescribed`: the profile that everyone should play next.
* `stickAndCarrot`: the stick-and-carrot strategies.
* `stickValue`: a player's value when a punishment is about to start.

## Theorems

* `update_stickAndCarrot`: the profile played when one player departs.
* `isOnTrack_historyAfter`: one period of following the strategies puts play back on track.
* `play_stickAndCarrot_succ`: after the first period, `c` is played in every period.
* `play_stickAndCarrot`: from the start of the game, `c` is played in every period.
* `value_stickAndCarrot`: the value of following the strategies, after any history.
* `stickAndCarrot_isSubgamePerfect`: subgame perfection from one inequality for each phase.
* `constraint_of_stickAndCarrot`: those inequalities are also necessary.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191–225. [DOI: 10.1016/0022-0531(86)90025-6](https://doi.org/10.1016/0022-0531(86)90025-6).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ}

open Classical in
/-- The last period's play was the prescribed one: `c` when on track, and `s` otherwise. -/
def IsOnTrack (c s : ∀ i, A i) : History A → Prop
  | [] => True
  | a :: h => a = if IsOnTrack c s h then c else s

open Classical in
/-- The profile that everyone should play after `h`. -/
noncomputable def prescribed (c s : ∀ i, A i) (h : History A) : ∀ i, A i :=
  if IsOnTrack c s h then c else s

/-- Play `c`. After any departure, play `s` once and then return to `c`. -/
noncomputable def stickAndCarrot (c s : ∀ i, A i) (i : ι) : RepeatedStrategy A i :=
  fun h => prescribed c s h i

/-- A player's value from one period of `s` followed by `c` forever. -/
def stickValue (G : StrategicGame ι A ℝ) (δ : ℝ) (c s : ∀ i, A i) (i : ι) : ℝ :=
  (1 - δ) * G.payoff i s + δ * G.payoff i c

/-- If only player `i` departs, the rest play their part of the prescribed profile. -/
theorem update_stickAndCarrot [DecidableEq ι] (c s : ∀ i, A i) (i : ι) (τ : RepeatedStrategy A i)
    (h : History A) :
    (fun j => Function.update (stickAndCarrot c s) i τ j h) =
      Function.update (prescribed c s h) i (τ h) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, stickAndCarrot]

/-- One period of following the strategies puts play back on track. -/
theorem isOnTrack_historyAfter (c s : ∀ i, A i) (h : History A) (t : ℕ) :
    IsOnTrack c s (historyAfter (stickAndCarrot c s) h (t + 1)) := rfl

/-- After the first period, everyone who follows the strategies plays `c`. -/
theorem play_stickAndCarrot_succ (c s : ∀ i, A i) (h : History A) (t : ℕ) :
    play (stickAndCarrot c s) h (t + 1) = c :=
  ite_eq_left (isOnTrack_historyAfter c s h t)

/-- From the start of the game, everyone who follows the strategies always plays `c`. -/
theorem play_stickAndCarrot (c s : ∀ i, A i) (t : ℕ) : play (stickAndCarrot c s) [] t = c := by
  cases t with
  | zero => exact ite_eq_left trivial
  | succ t => exact play_stickAndCarrot_succ c s [] t

open Classical in
/-- Following the strategies is worth `c`'s payoff on track, and `stickValue` off it. -/
theorem value_stickAndCarrot (G : StrategicGame ι A ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c s : ∀ i, A i) (h : History A) (i : ι) :
    value G δ (stickAndCarrot c s) h i =
      (if IsOnTrack c s h then G.payoff i c else stickValue G δ c s i : ℝ) := by
  have hvalue := averagePayoff_eq (u := fun t => G.payoff i (play (stickAndCarrot c s) h t))
    (d := G.payoff i (prescribed c s h)) hδ0 hδ1 rfl
    (fun t => congrArg (G.payoff i) (play_stickAndCarrot_succ c s h t))
  rw [value, hvalue, prescribed]
  split_ifs
  · congr 1
    ring
  · rfl

/-- Stick-and-carrot strategies are subgame perfect if no player gains from one period of departing
from `c`, or from the punishment `s`, when a fresh punishment follows. (Abreu 1986.) -/
theorem stickAndCarrot_isSubgamePerfect [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c s : ∀ i, A i}
    (hc : ∀ i x, (1 - δ) * G.payoff i (Function.update c i x) + δ * stickValue G δ c s i ≤
      G.payoff i c)
    (hs : ∀ i x, (1 - δ) * G.payoff i (Function.update s i x) + δ * stickValue G δ c s i ≤
      stickValue G δ c s i) :
    IsSubgamePerfect G δ (stickAndCarrot c s) := by
  classical
  refine isSubgamePerfect_iff.2 fun h i τ => ?_
  rw [value_stickAndCarrot G hδ0 hδ1]
  set σ := Function.update (stickAndCarrot c s) i τ with hσ
  refine averagePayoff_le (m := min (G.payoff i c) (stickValue G δ c s i))
    (w := fun t => if IsOnTrack c s (historyAfter σ h t) then G.payoff i c
      else stickValue G δ c s i) hδ0 hδ1 (fun t => ?_) (fun t => ?_)
  · have hplay : play σ h t =
        Function.update (prescribed c s (historyAfter σ h t)) i (τ (historyAfter σ h t)) :=
      update_stickAndCarrot c s i τ _
    have hnext : IsOnTrack c s (historyAfter σ h (t + 1)) ↔
        play σ h t = prescribed c s (historyAfter σ h t) := Iff.rfl
    simp only [hnext]
    by_cases htrack : IsOnTrack c s (historyAfter σ h t)
    · have hpre : prescribed c s (historyAfter σ h t) = c := ite_eq_left htrack
      rw [hpre] at hplay ⊢
      rw [ite_eq_left htrack]
      by_cases heq : play σ h t = c
      · rw [ite_eq_left heq, heq]
        linarith
      · rw [ite_eq_right heq, hplay]
        exact hc i _
    · have hpre : prescribed c s (historyAfter σ h t) = s := ite_eq_right htrack
      rw [hpre] at hplay ⊢
      rw [ite_eq_right htrack]
      by_cases heq : play σ h t = s
      · rw [ite_eq_left heq, heq, stickValue]
      · rw [ite_eq_right heq, hplay]
        exact hs i _
  · split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _

open Classical in
/-- If the strategies are subgame perfect, no actual departure from the prescribed profile pays when
a punishment follows. -/
theorem constraint_of_stickAndCarrot [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c s : ∀ i, A i}
    (hσ : IsSubgamePerfect G δ (stickAndCarrot c s)) (h : History A) (i : ι) (x : A i)
    (hx : Function.update (prescribed c s h) i x ≠ prescribed c s h) :
    (1 - δ) * G.payoff i (Function.update (prescribed c s h) i x) + δ * stickValue G δ c s i ≤
      if IsOnTrack c s h then G.payoff i c else stickValue G δ c s i := by
  -- Deviate to `x` once, right after `h`, and follow the strategies from then on.
  set τ : RepeatedStrategy A i := fun h' => if h' = h then x else stickAndCarrot c s i h' with hτ
  set σ := Function.update (stickAndCarrot c s) i τ
  have hfirst : play σ h 0 = Function.update (prescribed c s h) i x := by
    refine (update_stickAndCarrot c s i τ h).trans ?_
    rw [hτ]
    exact congrArg _ (ite_eq_left rfl)
  have hfollow : ∀ t, play σ h (t + 1) = prescribed c s (historyAfter σ h (t + 1)) := by
    intro t
    refine (update_stickAndCarrot c s i τ _).trans ?_
    have hne : historyAfter σ h (t + 1) ≠ h := by
      intro heq
      have hl := length_historyAfter σ h (t + 1)
      rw [heq] at hl
      omega
    have hτt : τ (historyAfter σ h (t + 1)) = prescribed c s (historyAfter σ h (t + 1)) i :=
      ite_eq_right hne
    rw [hτt, Function.update_eq_self]
  have hoff : ¬ IsOnTrack c s (historyAfter σ h 1) := fun hon => hx (hfirst ▸ hon)
  have hon : ∀ t, IsOnTrack c s (historyAfter σ h (t + 2)) := fun t => hfollow t
  have hrest : averagePayoff δ (fun t => G.payoff i (play σ h (t + 1))) =
      ((1 - δ) * G.payoff i s + δ * G.payoff i c : ℝ) :=
    averagePayoff_eq hδ0 hδ1 (congrArg (G.payoff i) ((hfollow 0).trans (ite_eq_right hoff)))
      (fun t => congrArg (G.payoff i) ((hfollow (t + 1)).trans (ite_eq_left (hon t))))
  have hdev : value G δ σ h i =
      ((1 - δ) * G.payoff i (Function.update (prescribed c s h) i x) +
        δ * ((1 - δ) * G.payoff i s + δ * G.payoff i c) : ℝ) := by
    rw [value, averagePayoff_succ (u := fun t => G.payoff i (play σ h t)) hδ0 hrest, hfirst]
  have hle := isSubgamePerfect_iff.1 hσ h i τ
  rw [hdev, value_stickAndCarrot G hδ0 hδ1] at hle
  exact EReal.coe_le_coe_iff.mp hle

end Leancollusion
