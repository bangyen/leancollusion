/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.DiscountedValue
public import MathEconLib.GameTheory.Strategic.Basic
import Mathlib.Tactic

/-!
# Infinitely repeated games with discounting

The same strategic game is played every period and past play is public. Neither the players nor
their actions need be finite, and payoffs need not be bounded. Values are extended reals: see
`Leancollusion.DiscountedValue`.

## Definitions

* `History`: the profiles played so far, latest first.
* `RepeatedStrategy`: a player's action after every history.
* `historyAfter`, `play`: the path that strategies generate from a given history.
* `value`: a player's value in the subgame after a history.
* `IsSubgamePerfect`: no player gains by changing strategy in any subgame.
* `IsRepeatedNash`: no player gains by changing strategy at the start.

## Theorems

* `length_historyAfter`: how long a history is after `t` more periods.
* `historyAfter_succ`: play from the next history on.
* `isRepeatedNash`: subgame-perfect equilibria are Nash equilibria.
* `value_of_constant`: the value of playing the same profile in every period.
-/

@[expose] public section

namespace Leancollusion

open Filter Finset MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ}

/-- The action profiles played so far, latest first. -/
abbrev History (A : ι → Type*) := List (∀ i, A i)

/-- A pure strategy for the repeated game picks an action after every history. -/
abbrev RepeatedStrategy (A : ι → Type*) (i : ι) := History A → A i

/-- The history `t` periods after `h`, when play follows `σ`. -/
def historyAfter (σ : ∀ i, RepeatedStrategy A i) (h : History A) : ℕ → History A
  | 0 => h
  | t + 1 => (fun i => σ i (historyAfter σ h t)) :: historyAfter σ h t

/-- Each period adds one profile to the history. -/
theorem length_historyAfter (σ : ∀ i, RepeatedStrategy A i) (h : History A) (t : ℕ) :
    (historyAfter σ h t).length = h.length + t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [historyAfter, List.length_cons, ih, Nat.add_assoc]

/-- Play from `h` on is play from the next history on, one period later. -/
theorem historyAfter_succ (σ : ∀ i, RepeatedStrategy A i) (h : History A) (t : ℕ) :
    historyAfter σ h (t + 1) = historyAfter σ ((fun i => σ i h) :: h) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [historyAfter, ih, historyAfter]

/-- The profile played `t` periods after `h`, when play follows `σ`. -/
def play (σ : ∀ i, RepeatedStrategy A i) (h : History A) (t : ℕ) : ∀ i, A i :=
  fun i => σ i (historyAfter σ h t)

/-- Player `i`'s value from play after `h` when everyone follows `σ`. -/
noncomputable def value (G : StrategicGame ι A ℝ) (δ : ℝ) (σ : ∀ i, RepeatedStrategy A i)
    (h : History A) (i : ι) : EReal :=
  averagePayoff δ fun t => G.payoff i (play σ h t)

/-- After every history, on or off the path, no player gains by switching to any other strategy. -/
def IsSubgamePerfect [DecidableEq ι] (G : StrategicGame ι A ℝ) (δ : ℝ)
    (σ : ∀ i, RepeatedStrategy A i) : Prop :=
  ∀ (h : History A) (i : ι) (τ : RepeatedStrategy A i),
    value G δ (Function.update σ i τ) h i ≤ value G δ σ h i

/-- At the start of the game, no player gains by switching to any other strategy. Threats need not
be credible: play after a departure may be irrational. -/
def IsRepeatedNash [DecidableEq ι] (G : StrategicGame ι A ℝ) (δ : ℝ)
    (σ : ∀ i, RepeatedStrategy A i) : Prop :=
  ∀ (i : ι) (τ : RepeatedStrategy A i),
    value G δ (Function.update σ i τ) [] i ≤ value G δ σ [] i

/-- Subgame-perfect equilibria are Nash equilibria. -/
theorem IsSubgamePerfect.isRepeatedNash [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {σ : ∀ i, RepeatedStrategy A i} (hσ : IsSubgamePerfect G δ σ) : IsRepeatedNash G δ σ :=
  hσ []

/-- If the same profile is played in every period, its payoffs are the values. -/
theorem value_of_constant {G : StrategicGame ι A ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i, RepeatedStrategy A i} {c : ∀ i, A i} (hplay : ∀ t, play σ [] t = c) (i : ι) :
    value G δ σ [] i = (G.payoff i c : ℝ) := by
  rw [value, averagePayoff_eq (u := fun t => G.payoff i (play σ [] t)) hδ0 hδ1
    (congrArg _ (hplay 0)) fun t => congrArg _ (hplay (t + 1))]
  congr 1
  ring

end Leancollusion
