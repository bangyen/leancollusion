/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.RepeatedGame
import Mathlib.Tactic

/-!
# One-shot deviations in a general repeated game

A player who departs once and then goes back to the original strategy ends up in another subgame of
the same strategies. So in a subgame-perfect equilibrium, one departure followed by the worst
continuation value cannot pay. This is the easy half of the one-shot deviation principle, and needs
no bound on payoffs.

## Theorems

* `le_averagePayoff`: a stream is worth at least its first payoff and a bound on the rest.
* `historyAfter_oneShot`: after a one-shot departure, play follows the original strategies.
* `oneShot_le_value`: a one-shot departure followed by the worst continuation does not pay.
* `secure_le_value`: the same for Nash equilibria, when the player then guarantees a payoff.
* `le_value_of_secure`: a payoff that a player can guarantee bounds the player's value.
-/

@[expose] public section

namespace Leancollusion

open Filter Finset MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ}

/-- If a stream is worth at least `v` from the second period on, the whole stream is worth at least
its first payoff and `v`, weighted by `1 - δ` and `δ`. -/
theorem le_averagePayoff {u : ℕ → ℝ} {v : ℝ} (hδ0 : 0 ≤ δ)
    (hv : (v : EReal) ≤ averagePayoff δ fun t => u (t + 1)) :
    (((1 - δ) * u 0 + δ * v : ℝ) : EReal) ≤ averagePayoff δ u := by
  rcases hδ0.eq_or_lt with rfl | hδ0
  · -- With no weight on the future, only the first payoff counts.
    have hsum : ∀ T, (1 - 0) * ∑ t ∈ range (T + 1), (0 : ℝ) ^ t * u t = (1 - 0) * u 0 + 0 * v := by
      intro T
      rw [sum_range_succ', sum_eq_zero fun t _ => by rw [zero_pow t.succ_ne_zero, zero_mul]]
      ring
    have hlim : Tendsto (fun T => (((1 - 0) * ∑ t ∈ range T, (0 : ℝ) ^ t * u t : ℝ) : EReal)) atTop
        (nhds (((1 - 0) * u 0 + 0 * v : ℝ) : EReal)) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      simp only [hsum]
      exact tendsto_const_nhds
    exact hlim.limsup_eq.ge
  by_contra hlt
  obtain ⟨z, hz, hzv⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
  have hzv := EReal.coe_lt_coe_iff.mp hzv
  have hev := (tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hz)
  have hle : averagePayoff δ (fun t => u (t + 1)) ≤ (((z - (1 - δ) * u 0) / δ : ℝ) : EReal) := by
    refine limsup_le_of_le (h := hev.mono fun T hT => EReal.coe_le_coe_iff.mpr ?_)
    have hT := EReal.coe_lt_coe_iff.mp hT
    have hsum : ∑ t ∈ range (T + 1), δ ^ t * u t =
        δ * ∑ t ∈ range T, δ ^ t * u (t + 1) + u 0 := by
      rw [sum_range_succ', mul_sum, pow_zero, one_mul]
      congr 1
      exact sum_congr rfl fun t _ => by ring
    rw [hsum] at hT
    rw [le_div_iff₀ hδ0]
    linarith
  have hvz := EReal.coe_le_coe_iff.mp (hv.trans hle)
  rw [le_div_iff₀ hδ0] at hvz
  linarith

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
  refine le_trans ?_ (hσ h i fun h' => if h' = h then x else σ i h')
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

/-- If some action earns player `i` exactly `v` whatever the others do, then `i`'s value in a
subgame-perfect equilibrium is never below `v`. -/
theorem le_value_of_secure [DecidableEq ι] {G : StrategicGame ι A ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i, RepeatedStrategy A i} (hσ : IsSubgamePerfect G δ σ) {i : ι} {x : A i} {v : ℝ}
    (hx : ∀ a : ∀ i, A i, a i = x → G.payoff i a = v) (h : History A) :
    (v : EReal) ≤ value G δ σ h i := by
  refine le_trans (le_of_eq ?_) (hσ h i fun _ => x)
  have hpay : ∀ t, G.payoff i (play (Function.update σ i fun _ => x) h t) = v := by
    refine fun t => hx _ ?_
    change Function.update σ i (fun _ => x) i _ = x
    rw [Function.update_self]
  rw [value, averagePayoff_eq (u := fun t => G.payoff i
    (play (Function.update σ i fun _ => x) h t)) hδ0 hδ1 (hpay 0) fun t => hpay (t + 1)]
  congr 1
  ring

open Classical in
/-- In a Nash equilibrium of the repeated game, departing once and then taking an action that
guarantees `v` does not pay. -/
theorem secure_le_value [DecidableEq ι] {G : StrategicGame ι A ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i, RepeatedStrategy A i} (hσ : IsRepeatedNash G δ σ) {i : ι} {x : A i} {v : ℝ}
    (hx : ∀ a : ∀ i, A i, a i = x → G.payoff i a = v) (y : A i) :
    (((1 - δ) * G.payoff i (Function.update (fun j => σ j []) i y) + δ * v : ℝ) : EReal) ≤
      value G δ σ [] i := by
  refine le_trans (le_of_eq ?_) (hσ i fun h => if h = [] then y else x)
  set σ' := Function.update σ i fun h => if h = [] then y else x with hσ'
  have hfirst : play σ' [] 0 = Function.update (fun j => σ j []) i y := by
    funext j
    change σ' j [] = _
    by_cases hj : j = i
    · subst hj
      rw [hσ', Function.update_self, Function.update_self]
      exact ite_eq_left rfl
    · rw [hσ', Function.update_of_ne hj, Function.update_of_ne hj]
  have hlater : ∀ t, G.payoff i (play σ' [] (t + 1)) = v := by
    refine fun t => hx _ ?_
    change σ' i (historyAfter σ' [] (t + 1)) = x
    rw [hσ', Function.update_self]
    exact ite_eq_right (List.cons_ne_nil _ _)
  rw [value, averagePayoff_eq (u := fun t => G.payoff i (play σ' [] t)) hδ0 hδ1
    (congrArg _ hfirst) hlater]

end Leancollusion
