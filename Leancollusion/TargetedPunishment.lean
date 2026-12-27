/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.RepeatedGame
import Mathlib.Tactic

/-!
# Targeted punishments in a general repeated game

Everyone follows a target path of profiles. If one player departs, everyone switches to that
player's own punishment path, from its start. A path may last any number of periods and treat the
players differently. If a player departs from a punishment, that player's path starts next.

These are Abreu's simple strategy profiles. `Leancollusion.StickAndCarrot` is similar, but its
punishment lasts one period and is the same whoever departs.

As with grim trigger, the proof follows a deviator period by period, and needs neither finitely many
actions nor bounded payoffs. It only needs the values along the paths to be bounded.

## Definitions

* `Phase`: the path being followed, and how many periods of it have passed.
* `nextPhase`: the phase after a profile is played.
* `phase`: the phase after a history.
* `simpleStrategy`: follow the current path.

## Theorems

* `averagePayoff_eq_of_recursion`: the value of a stream from its period-by-period recursion.
* `nextPhase_self`: following a path moves one period along it.
* `nextPhase_update`: a departure by one player starts that player's punishment.
* `phase_historyAfter`: following the strategies stays on the current path.
* `play_simpleStrategy_eq`: following the strategies plays the rest of the current path.
* `play_simpleStrategy`: from the start of the game, the target path is played.
* `value_simpleStrategy`: the value of following the strategies, after any history.
* `simpleStrategy_isSubgamePerfect`: subgame perfection from one inequality for each phase.

## References

* Dilip Abreu (1988), *On the Theory of Infinitely Repeated Games with Discounting*, Econometrica
  56(2), 383-396.
-/

@[expose] public section

namespace Leancollusion

open Filter Finset MathEconLib.GameTheory

variable {ι : Type*} {A : ι → Type*} {δ : ℝ}

/-- If `w` is bounded, and `w` today is always one period of `u` followed by `w` tomorrow, then the
stream `u` is worth `w` at the start. -/
theorem averagePayoff_eq_of_recursion {u w : ℕ → ℝ} {M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hstep : ∀ t, w t = (1 - δ) * u t + δ * w (t + 1)) (hw : ∀ t, |w t| ≤ M) :
    averagePayoff δ u = (w 0 : ℝ) := by
  have hsum : ∀ T, (1 - δ) * ∑ t ∈ range T, δ ^ t * u t = w 0 - δ ^ T * w T := by
    intro T
    induction T with
    | zero => simp only [range_zero, sum_empty, mul_zero, pow_zero, one_mul, sub_self]
    | succ T ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      linear_combination (-(δ ^ T)) * hstep T
  have hpow : Tendsto (fun T : ℕ => δ ^ T * M) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const M
    rwa [zero_mul] at h
  have hzero : Tendsto (fun T : ℕ => δ ^ T * w T) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun T => ?_) hpow
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 T)]
    exact mul_le_mul_of_nonneg_left (hw T) (pow_nonneg hδ0 T)
  have hlim : Tendsto (fun T => (1 - δ) * ∑ t ∈ range T, δ ^ t * u t) atTop (nhds (w 0)) := by
    simp only [hsum]
    have h := hzero.const_sub (w 0)
    rwa [sub_zero] at h
  exact ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq

/-- The path being followed and the number of periods of it already played. The path is `none` for
the target, and `some i` for the punishment of player `i`. -/
abbrev Phase (ι : Type*) := Option ι × ℕ

open Classical in
/-- The phase after `a` is played. If exactly one player departed from the current path, that
player's punishment starts. Otherwise play moves along the path. -/
noncomputable def nextPhase (P : Option ι → ℕ → ∀ i, A i) (φ : Phase ι) (a : ∀ i, A i) : Phase ι :=
  if h : ∃ i, a i ≠ P φ.1 φ.2 i ∧ ∀ j, j ≠ i → a j = P φ.1 φ.2 j then (some h.choose, 0)
  else (φ.1, φ.2 + 1)

/-- The phase after a history. The game starts at the beginning of the target path. -/
noncomputable def phase (P : Option ι → ℕ → ∀ i, A i) : History A → Phase ι
  | [] => (none, 0)
  | a :: h => nextPhase P (phase P h) a

/-- Follow the current path. -/
noncomputable def simpleStrategy (P : Option ι → ℕ → ∀ i, A i) (i : ι) : RepeatedStrategy A i :=
  fun h => P (phase P h).1 (phase P h).2 i

/-- When everyone follows the path, play moves one period along it. -/
theorem nextPhase_self (P : Option ι → ℕ → ∀ i, A i) (φ : Phase ι) :
    nextPhase P φ (P φ.1 φ.2) = (φ.1, φ.2 + 1) :=
  dite_eq_right fun ⟨_, hi, _⟩ => hi rfl

/-- When only player `i` departs from the path, the punishment of `i` starts. -/
theorem nextPhase_update [DecidableEq ι] (P : Option ι → ℕ → ∀ i, A i) (φ : Phase ι) {i : ι}
    {x : A i} (hx : x ≠ P φ.1 φ.2 i) :
    nextPhase P φ (Function.update (P φ.1 φ.2) i x) = (some i, 0) := by
  have h : ∃ j, Function.update (P φ.1 φ.2) i x j ≠ P φ.1 φ.2 j ∧
      ∀ l, l ≠ j → Function.update (P φ.1 φ.2) i x l = P φ.1 φ.2 l :=
    ⟨i, by rwa [Function.update_self], fun l hl => Function.update_of_ne hl _ _⟩
  have hi : h.choose = i := by
    by_contra hne
    exact h.choose_spec.1 (Function.update_of_ne hne _ _)
  have hnext : nextPhase P φ (Function.update (P φ.1 φ.2) i x) = (some h.choose, 0) :=
    dite_eq_left h
  rw [hnext, hi]

/-- Everyone who follows the strategies stays on the current path. -/
theorem phase_historyAfter (P : Option ι → ℕ → ∀ i, A i) (h : History A) (t : ℕ) :
    phase P (historyAfter (simpleStrategy P) h t) = ((phase P h).1, (phase P h).2 + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hnext : phase P (historyAfter (simpleStrategy P) h (t + 1)) =
        ((phase P (historyAfter (simpleStrategy P) h t)).1,
          (phase P (historyAfter (simpleStrategy P) h t)).2 + 1) :=
      nextPhase_self P (phase P (historyAfter (simpleStrategy P) h t))
    rw [hnext]
    simp only [ih, Nat.add_assoc]

/-- The profile played `t` periods after `h` is the one `t` periods further along the path. -/
theorem play_simpleStrategy_eq (P : Option ι → ℕ → ∀ i, A i) (h : History A) (t : ℕ) :
    play (simpleStrategy P) h t = P (phase P h).1 ((phase P h).2 + t) := by
  funext j
  change P (phase P (historyAfter (simpleStrategy P) h t)).1
    (phase P (historyAfter (simpleStrategy P) h t)).2 j = _
  simp only [phase_historyAfter]

/-- From the start of the game, everyone who follows the strategies plays the target path. -/
theorem play_simpleStrategy (P : Option ι → ℕ → ∀ i, A i) (t : ℕ) :
    play (simpleStrategy P) [] t = P none t := by
  have h := play_simpleStrategy_eq P [] t
  simpa only [phase, Nat.zero_add] using h

/-- Following the strategies is worth the value of the rest of the current path. Here `W o t i` is
player `i`'s value from period `t` of path `o` on. -/
theorem value_simpleStrategy (G : StrategicGame ι A ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {P : Option ι → ℕ → ∀ i, A i} {W : Option ι → ℕ → ι → ℝ}
    (hW : ∀ o t i, W o t i = (1 - δ) * G.payoff i (P o t) + δ * W o (t + 1) i)
    (hbound : ∀ i, ∃ M, ∀ o t, |W o t i| ≤ M) (h : History A) (i : ι) :
    value G δ (simpleStrategy P) h i = (W (phase P h).1 (phase P h).2 i : ℝ) := by
  obtain ⟨M, hM⟩ := hbound i
  exact averagePayoff_eq_of_recursion (w := fun t => W (phase P h).1 ((phase P h).2 + t) i)
    hδ0 hδ1 (fun t => by rw [play_simpleStrategy_eq]; exact hW _ _ i) (fun t => hM _ _)

/-- Simple strategies are subgame perfect if, in every period of every path, no player gains from
one departure followed by that player's own punishment. (Abreu 1988.) -/
theorem simpleStrategy_isSubgamePerfect [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {P : Option ι → ℕ → ∀ i, A i} {W : Option ι → ℕ → ι → ℝ}
    (hW : ∀ o t i, W o t i = (1 - δ) * G.payoff i (P o t) + δ * W o (t + 1) i)
    (hbound : ∀ i, ∃ M, ∀ o t, |W o t i| ≤ M)
    (hdev : ∀ o t i x, (1 - δ) * G.payoff i (Function.update (P o t) i x) + δ * W (some i) 0 i ≤
      W o t i) :
    IsSubgamePerfect G δ (simpleStrategy P) := by
  intro h i τ
  rw [value_simpleStrategy G hδ0 hδ1 hW hbound]
  obtain ⟨M, hM⟩ := hbound i
  refine averagePayoff_le (m := -M)
    (w := fun t => W (phase P (historyAfter (Function.update (simpleStrategy P) i τ) h t)).1
      (phase P (historyAfter (Function.update (simpleStrategy P) i τ) h t)).2 i)
    hδ0 hδ1 (fun t => ?_) (fun t => (abs_le.mp (hM _ _)).1)
  -- Only `i` can depart, so either play moves along the path or the punishment of `i` starts.
  have key : ∀ (φ : Phase ι) (x : A i),
      (1 - δ) * G.payoff i (Function.update (P φ.1 φ.2) i x) +
        δ * W (nextPhase P φ (Function.update (P φ.1 φ.2) i x)).1
          (nextPhase P φ (Function.update (P φ.1 φ.2) i x)).2 i ≤ W φ.1 φ.2 i := by
    intro φ x
    by_cases hx : x = P φ.1 φ.2 i
    · rw [hx, Function.update_eq_self, nextPhase_self]
      exact (hW φ.1 φ.2 i).ge
    · rw [nextPhase_update P φ hx]
      exact hdev φ.1 φ.2 i x
  have hplay : play (Function.update (simpleStrategy P) i τ) h t =
      Function.update
        (P (phase P (historyAfter (Function.update (simpleStrategy P) i τ) h t)).1
          (phase P (historyAfter (Function.update (simpleStrategy P) i τ) h t)).2) i
        (τ (historyAfter (Function.update (simpleStrategy P) i τ) h t)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [play, Function.update_self]
    · simp only [play, Function.update_of_ne hj, simpleStrategy]
  have hnext : phase P (historyAfter (Function.update (simpleStrategy P) i τ) h (t + 1)) =
      nextPhase P (phase P (historyAfter (Function.update (simpleStrategy P) i τ) h t))
        (play (Function.update (simpleStrategy P) i τ) h t) := rfl
  simp only [hnext, hplay]
  exact key _ _

end Leancollusion
