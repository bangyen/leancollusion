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
-/

@[expose] public section

namespace Leancollusion

open Filter Finset MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ}

/-- If a stream is worth at least `v` from the second period on, the whole stream is worth at least
its first payoff and `v`, weighted by `1 - δ` and `δ`. -/
theorem le_averagePayoff {u : ℕ → ℝ} {v : ℝ} (hδ0 : 0 < δ)
    (hv : (v : EReal) ≤ averagePayoff δ fun t => u (t + 1)) :
    (((1 - δ) * u 0 + δ * v : ℝ) : EReal) ≤ averagePayoff δ u := by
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
  have hlen : ∀ (g : History A) (t : ℕ), (historyAfter σ g t).length = g.length + t := by
    intro g t
    induction t with
    | zero => rfl
    | succ t ih => rw [historyAfter, List.length_cons, ih, Nat.add_assoc]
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
      have hl := hlen (Function.update (fun j => σ j h) j x :: h) t
      rw [heq, List.length_cons] at hl
      omega
    · rw [Function.update_of_ne hj]

/-- In a subgame-perfect equilibrium where player `i`'s value is never below `v`, no single
departure pays, even if only `v` follows. -/
theorem oneShot_le_value [DecidableEq ι] (G : StrategicGame ι A ℝ) (hδ0 : 0 < δ)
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

end Leancollusion
