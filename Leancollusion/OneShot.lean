/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.RepeatedGame

/-!
# One-shot deviations in a general repeated game

A player who departs once and then goes back to the original strategy ends up in another subgame of
the same strategies. So in a subgame-perfect equilibrium, one departure followed by the worst
continuation value cannot pay. This is the easy half of the one-shot deviation principle, and needs
no bound on payoffs.

## Theorems

* `value_succ`: a value from today's payoff and tomorrow's value.
* `historyAfter_oneShot`: after a one-shot departure, play follows the original strategies.
* `oneShot_le_value`: a one-shot departure followed by the worst continuation does not pay.
* `secure_le_value`: the same for Nash equilibria, when the player then guarantees a payoff.
* `le_value_of_secure`: a payoff that a player can guarantee bounds the player's value.
-/

@[expose] public section

namespace Leancollusion

open Filter Finset MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ}

/-- A player's value is today's payoff and the value from tomorrow on, weighted by `1 - δ` and
`δ`. -/
theorem value_succ (G : StrategicGame ι A ℝ) (hδ0 : 0 ≤ δ) (σ : ∀ i, RepeatedStrategy A i)
    (h : History A) (i : ι) {v : ℝ} (hv : value G δ σ ((fun j => σ j h) :: h) i = v) :
    value G δ σ h i = ((1 - δ) * G.payoff i (fun j => σ j h) + δ * v : ℝ) := by
  refine averagePayoff_succ (u := fun t => G.payoff i (play σ h t)) hδ0 (Eq.trans ?_ hv)
  have hplay : ∀ t, play σ h (t + 1) = play σ ((fun j => σ j h) :: h) t := fun t =>
    (List.cons.inj (historyAfter_succ σ h (t + 1))).1
  simp only [hplay]
  rfl

open Classical in
/-- If player `i` departs from `σ` only right after `h`, later play follows `σ` itself. -/
theorem historyAfter_oneShot [DecidableEq ι] (σ : ∀ i, RepeatedStrategy A i) (h : History A)
    (i : ι) (x : A i) (t : ℕ) :
    historyAfter (Function.update σ i fun h' => if h' = h then x else σ i h') h (t + 1) =
      historyAfter σ (Function.update (fun j => σ j h) i x :: h) t := by
  induction t with
  | zero =>
    change _ :: h = _ :: h
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      exact ite_eq_left rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      rfl
  | succ t ih =>
    rw [historyAfter, ih, historyAfter]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      refine ite_eq_right fun heq => ?_
      have hl := length_historyAfter σ (Function.update (fun j => σ j h) j x :: h) t
      rw [heq, List.length_cons] at hl
      omega
    · rw [Function.update_of_ne hj]

/-- In a subgame-perfect equilibrium where player `i`'s value is never below `v`, no single
departure pays, even if only `v` follows. -/
theorem oneShot_le_value [DecidableEq ι] (G : StrategicGame ι A ℝ) (hδ0 : 0 ≤ δ)
    {σ : ∀ i, RepeatedStrategy A i} (hσ : IsSubgamePerfect G δ σ) {i : ι} {v : ℝ}
    (hv : ∀ h, (v : EReal) ≤ value G δ σ h i) (h : History A) (x : A i) :
    (((1 - δ) * G.payoff i (Function.update (fun j => σ j h) i x) + δ * v : ℝ) : EReal) ≤
      value G δ σ h i := by
  classical
  refine le_trans ?_ (isSubgamePerfect_iff.1 hσ h i fun h' => if h' = h then x else σ i h')
  set σ' := Function.update σ i fun h' => if h' = h then x else σ i h' with hσ'
  have hhist := historyAfter_oneShot σ h i x
  have hfirst : play σ' h 0 = Function.update (fun j => σ j h) i x :=
    (List.cons.inj (hhist 0)).1
  have hlater : ∀ t, play σ' h (t + 1) =
      play σ (Function.update (fun j => σ j h) i x :: h) t := fun t =>
    (List.cons.inj (hhist (t + 1))).1
  rw [← hfirst]
  refine le_averagePayoff (u := fun t => G.payoff i (play σ' h t)) hδ0 ?_
  simp only [hlater]
  exact hv _

/-- A stream that never pays less than `v` is worth at least `v`. -/
private theorem le_averagePayoff_of_le {u : ℕ → ℝ} {v : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hu : ∀ t, v ≤ u t) : (v : EReal) ≤ averagePayoff δ u := by
  have hv : averagePayoff δ (fun _ => v) = (v : ℝ) := by
    rw [averagePayoff_eq (u := fun _ => v) hδ0 hδ1 rfl fun _ => rfl]
    congr 1
    ring
  exact hv.ge.trans (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T =>
    EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hu t) (pow_nonneg hδ0 t)) (sub_nonneg.mpr hδ1.le))))

/-- If some action earns player `i` at least `v` whatever the others do, then `i`'s value in a
subgame-perfect equilibrium is never below `v`. -/
theorem le_value_of_secure [DecidableEq ι] {G : StrategicGame ι A ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i, RepeatedStrategy A i} (hσ : IsSubgamePerfect G δ σ) {i : ι} {x : A i} {v : ℝ}
    (hx : ∀ a : ∀ i, A i, a i = x → v ≤ G.payoff i a) (h : History A) :
    (v : EReal) ≤ value G δ σ h i := by
  refine le_trans ?_ (isSubgamePerfect_iff.1 hσ h i fun _ => x)
  refine le_averagePayoff_of_le hδ0 hδ1 fun t => hx _ ?_
  change Function.update σ i (fun _ => x) i _ = x
  rw [Function.update_self]

open Classical in
/-- In a Nash equilibrium of the repeated game, departing once and then taking an action that
guarantees `v` does not pay. -/
theorem secure_le_value [DecidableEq ι] {G : StrategicGame ι A ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i, RepeatedStrategy A i} (hσ : IsRepeatedNash G δ σ) {i : ι} {x : A i} {v : ℝ}
    (hx : ∀ a : ∀ i, A i, a i = x → v ≤ G.payoff i a) (y : A i) :
    (((1 - δ) * G.payoff i (Function.update (fun j => σ j []) i y) + δ * v : ℝ) : EReal) ≤
      value G δ σ [] i := by
  refine le_trans ?_ (isRepeatedNash_iff.1 hσ i fun h => if h = [] then y else x)
  set σ' := Function.update σ i fun h => if h = [] then y else x with hσ'
  have hfirst : play σ' [] 0 = Function.update (fun j => σ j []) i y := by
    funext j
    change σ' j [] = _
    by_cases hj : j = i
    · subst hj
      rw [hσ', Function.update_self, Function.update_self]
      exact ite_eq_left rfl
    · rw [hσ', Function.update_of_ne hj, Function.update_of_ne hj]
  have hlater : ∀ t, v ≤ G.payoff i (play σ' [] (t + 1)) := by
    refine fun t => hx _ ?_
    change σ' i (historyAfter σ' [] (t + 1)) = x
    rw [hσ', Function.update_self]
    exact ite_eq_right (List.cons_ne_nil _ _)
  rw [← hfirst]
  exact le_averagePayoff (u := fun t => G.payoff i (play σ' [] t)) hδ0
    (le_averagePayoff_of_le hδ0 hδ1 hlater)

end Leancollusion
