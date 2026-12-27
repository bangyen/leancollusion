/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.RepeatedGame
import Mathlib.Tactic

/-!
# Grim trigger in a general repeated game

Everyone plays the target profile `c` as long as nobody has ever departed from it, and the
punishment profile `p` forever after. If `p` is a Nash equilibrium of the stage game, this is
subgame perfect as soon as no single deviation from `c` pays.

The proof does not use the one-shot deviation principle, whose usual proof needs bounded payoffs.
It follows a deviator period by period: the continuation value is `c`'s payoff before a departure
and `p`'s payoff after one, and no action can beat it.

This is Friedman's trigger-strategy argument, for actions and payoffs that need not be bounded. His
existence result for equilibria that beat the stage game is not covered.

## Definitions

* `IsCooperative`: the target profile was played in every past period.
* `grimTrigger`: the grim-trigger strategies.

## Theorems

* `isCooperative_nil`: play starts out cooperative.
* `isCooperative_drop`: forgetting recent periods keeps a cooperative history cooperative.
* `update_grimTrigger`: the profile played when one player departs from grim trigger.
* `play_grimTrigger_eq`: what is played by everyone who follows grim trigger.
* `play_grimTrigger`: from the start of the game, `c` is played.
* `value_grimTrigger`: the value of following grim trigger, after any history.
* `deviation_value_le`: what a player can get by departing from grim trigger.
* `grimTrigger_isRepeatedNash`: grim trigger with a punishment that need not be credible.
* `grimTrigger_isSubgamePerfect`: grim trigger is subgame perfect under the incentive constraint.
* `constraint_of_isSubgamePerfect`: the constraint is also necessary.

## References

* James W. Friedman (1971), *A Non-cooperative Equilibrium for Supergames*, Review of Economic
  Studies 38(1), 1–12. [DOI: 10.2307/2296617](https://doi.org/10.2307/2296617).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ}

/-- The profile `c` was played in every past period. -/
def IsCooperative (c : ∀ i, A i) (h : History A) : Prop := ∀ a ∈ h, a = c

/-- Play starts out cooperative. -/
theorem isCooperative_nil (c : ∀ i, A i) : IsCooperative c [] :=
  fun _ ha => absurd ha List.not_mem_nil

/-- A cooperative history stays cooperative when recent periods are left out. -/
theorem isCooperative_drop {c : ∀ i, A i} {h : History A} {j l : ℕ} (hjl : j ≤ l)
    (hj : IsCooperative c (h.drop j)) : IsCooperative c (h.drop l) := by
  intro x hx
  refine hj x ?_
  rw [show l = j + (l - j) by omega, ← List.drop_drop] at hx
  exact List.mem_of_mem_drop hx

open Classical in
/-- Play `c` until anyone departs from it, then play `p` forever. -/
noncomputable def grimTrigger (c p : ∀ i, A i) (i : ι) : RepeatedStrategy A i :=
  fun h => if IsCooperative c h then c i else p i

open Classical in
/-- If only player `i` departs from grim trigger, the rest play their part of `c` or of `p`. -/
theorem update_grimTrigger [DecidableEq ι] (c p : ∀ i, A i) (i : ι) (τ : RepeatedStrategy A i)
    (h : History A) :
    (fun j => Function.update (grimTrigger c p) i τ j h) =
      Function.update (if IsCooperative c h then c else p) i (τ h) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, grimTrigger]
    split_ifs <;> rfl

open Classical in
/-- Everyone who follows grim trigger always plays `c`, or always `p`, depending on the past. -/
theorem play_grimTrigger_eq (c p : ∀ i, A i) (h : History A) (t : ℕ) :
    play (grimTrigger c p) h t = if IsCooperative c h then c else p := by
  have hprofile : ∀ h' : History A,
      (fun j => grimTrigger c p j h') = if IsCooperative c h' then c else p := by
    intro h'
    funext j
    rw [grimTrigger]
    split_ifs <;> rfl
  have hstate : ∀ t, IsCooperative c (historyAfter (grimTrigger c p) h t) ↔ IsCooperative c h := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← ih, historyAfter, hprofile, IsCooperative, List.forall_mem_cons]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      exact ite_eq_left h
  refine (hprofile _).trans ?_
  simp only [hstate]

/-- From the start of the game, everyone who follows grim trigger plays `c`. -/
theorem play_grimTrigger (c p : ∀ i, A i) (t : ℕ) : play (grimTrigger c p) [] t = c := by
  classical
  exact (play_grimTrigger_eq c p [] t).trans (ite_eq_left (isCooperative_nil c))

open Classical in
/-- Following grim trigger is worth `c`'s payoff if play has been cooperative, and `p`'s if not. -/
theorem value_grimTrigger (G : StrategicGame ι A ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (c p : ∀ i, A i) (h : History A) (i : ι) :
    value G δ (grimTrigger c p) h i =
      (G.payoff i (if IsCooperative c h then c else p) : ℝ) := by
  have hplay := play_grimTrigger_eq c p h
  have hvalue := averagePayoff_eq (u := fun t => G.payoff i (play (grimTrigger c p) h t))
    hδ0 hδ1 (congrArg (G.payoff i) (hplay 0)) (fun t => congrArg (G.payoff i) (hplay (t + 1)))
  rw [value, hvalue]
  congr 1
  ring

open Classical in
/-- What a player can get by departing from grim trigger, if the punishment holds the player to `v`
in every period. The punishment `p` need not be an equilibrium. -/
theorem deviation_value_le [DecidableEq ι] (G : StrategicGame ι A ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {c p : ∀ i, A i} {i : ι} {v : ℝ} (hp : ∀ x, G.payoff i (Function.update p i x) ≤ v)
    (hc : ∀ x, (1 - δ) * G.payoff i (Function.update c i x) + δ * v ≤ G.payoff i c)
    (h : History A) (τ : RepeatedStrategy A i) :
    value G δ (Function.update (grimTrigger c p) i τ) h i ≤
      (if IsCooperative c h then G.payoff i c else v : ℝ) := by
  set σ := Function.update (grimTrigger c p) i τ with hσ
  refine averagePayoff_le (m := min (G.payoff i c) v)
    (w := fun t => if IsCooperative c (historyAfter σ h t) then G.payoff i c else v)
    hδ0 hδ1 (fun t => ?_) (fun t => ?_)
  · have hplay : play σ h t = Function.update
        (if IsCooperative c (historyAfter σ h t) then c else p) i (τ (historyAfter σ h t)) :=
      update_grimTrigger c p i τ _
    have hnext : IsCooperative c (historyAfter σ h (t + 1)) ↔
        play σ h t = c ∧ IsCooperative c (historyAfter σ h t) := List.forall_mem_cons
    simp only [hnext]
    by_cases hcoop : IsCooperative c (historyAfter σ h t)
    · by_cases heq : play σ h t = c
      · rw [ite_eq_left ⟨heq, hcoop⟩, ite_eq_left hcoop, heq]
        linarith
      · rw [ite_eq_right fun h => heq h.1, hplay, ite_eq_left hcoop, ite_eq_left hcoop]
        exact hc _
    · rw [ite_eq_right fun h => hcoop h.2, hplay, ite_eq_right hcoop, ite_eq_right hcoop]
      linarith [mul_le_mul_of_nonneg_left (hp (τ (historyAfter σ h t))) (sub_nonneg.mpr hδ1.le)]
  · split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Grim trigger is subgame perfect if `p` is a stage-game Nash equilibrium and no player gains from
one period of deviating from `c` followed by `p` forever. Actions may be infinite and payoffs
unbounded. (Friedman 1971.) -/
theorem grimTrigger_isSubgamePerfect [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c p : ∀ i, A i} (hp : G.IsNash p)
    (hc : ∀ i x, (1 - δ) * G.payoff i (Function.update c i x) + δ * G.payoff i p ≤ G.payoff i c) :
    IsSubgamePerfect G δ (grimTrigger c p) := by
  classical
  refine isSubgamePerfect_iff.2 fun h i τ => ?_
  rw [value_grimTrigger G hδ0 hδ1, apply_ite (G.payoff i)]
  exact deviation_value_le G hδ0 hδ1 ((StrategicGame.isNash_iff G p).1 hp i) (hc i) h τ

/-- Grim trigger is a Nash equilibrium of the repeated game if the punishment holds each player to
`v i` and that is enough to deter a departure. The punishment need not be credible. -/
theorem grimTrigger_isRepeatedNash [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c p : ∀ i, A i} {v : ι → ℝ}
    (hp : ∀ i x, G.payoff i (Function.update p i x) ≤ v i)
    (hc : ∀ i x, (1 - δ) * G.payoff i (Function.update c i x) + δ * v i ≤ G.payoff i c) :
    IsRepeatedNash G δ (grimTrigger c p) := by
  classical
  refine isRepeatedNash_iff.2 fun i τ => ?_
  rw [value_grimTrigger G hδ0 hδ1, ite_eq_left (isCooperative_nil c)]
  exact (deviation_value_le G hδ0 hδ1 (hp i) (hc i) [] τ).trans
    (EReal.coe_le_coe_iff.mpr (ite_eq_left (isCooperative_nil c)).le)

/-- If grim trigger is subgame perfect, no actual departure from `c` pays when `p` follows. -/
theorem constraint_of_isSubgamePerfect [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {c p : ∀ i, A i}
    (hσ : IsSubgamePerfect G δ (grimTrigger c p)) (i : ι) (x : A i)
    (hx : Function.update c i x ≠ c) :
    (1 - δ) * G.payoff i (Function.update c i x) + δ * G.payoff i p ≤ G.payoff i c := by
  classical
  -- Deviate to `x` in the first period, then join the punishment.
  set τ : RepeatedStrategy A i := fun h => if h = [] then x else p i with hτ
  set σ := Function.update (grimTrigger c p) i τ
  have hfirst : play σ [] 0 = Function.update c i x := by
    refine (update_grimTrigger c p i τ []).trans ?_
    rw [ite_eq_left (isCooperative_nil c), hτ]
    rfl
  have hstate : ∀ t, ¬ IsCooperative c (historyAfter σ [] (t + 1)) := by
    intro t
    induction t with
    | zero => exact fun h => hx (hfirst ▸ h _ List.mem_cons_self)
    | succ t ih => exact fun h => ih fun a ha => h a (List.mem_cons_of_mem _ ha)
  have hlater : ∀ t, play σ [] (t + 1) = p := by
    intro t
    refine (update_grimTrigger c p i τ _).trans ?_
    rw [ite_eq_right (hstate t), hτ]
    exact Function.update_eq_self i p
  have hle := isSubgamePerfect_iff.1 hσ [] i τ
  have hdev : value G δ σ [] i =
      ((1 - δ) * G.payoff i (Function.update c i x) + δ * G.payoff i p : ℝ) :=
    averagePayoff_eq hδ0 hδ1 (congrArg (G.payoff i) hfirst)
      (fun t => congrArg (G.payoff i) (hlater t))
  rw [hdev, value_grimTrigger G hδ0 hδ1, ite_eq_left (isCooperative_nil c)] at hle
  exact EReal.coe_le_coe_iff.mp hle

end Leancollusion
