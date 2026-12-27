/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

/-!
# Infinitely repeated games with discounting

The same strategic game is played every period and past play is public. Neither the players nor
their actions need be finite, and payoffs need not be bounded.

Payoffs that are unbounded below can make a discounted sum diverge to `-∞`, so values are extended
reals. A value is the limit superior of the discounted averages over the first `T` periods. When
payoffs are bounded above it is an actual limit (`tendsto_averagePayoff`). When there is no limit,
the limit superior is the reading that most favours a deviator.

## Definitions

* `History`: the profiles played so far, latest first.
* `RepeatedStrategy`: a player's action after every history.
* `historyAfter`, `play`: the path that strategies generate from a given history.
* `averagePayoff`: the normalized discounted value of a stream of payoffs.
* `value`: a player's value in the subgame after a history.
* `IsSubgamePerfect`: no player gains by changing strategy in any subgame.
* `IsRepeatedNash`: no player gains by changing strategy at the start.

## Theorems

* `length_historyAfter`: how long a history is after `t` more periods.
* `historyAfter_succ`: play from the next history on.
* `isRepeatedNash`: subgame-perfect equilibria are Nash equilibria.
* `averagePayoff_le`: a bound on a stream's value from one-period inequalities.
* `averagePayoff_eq`: the value of a stream that is constant after the first period.
* `averagePayoff_le_of_le`: a bound from the first payoff and a bound on the rest.
* `averagePayoff_eq_of_two`: the same when the first two periods differ.
* `tendsto_averagePayoff`: with payoffs bounded above, the value is a limit.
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

/-- The discounted value of a stream of payoffs, normalized by `1 - δ`. -/
noncomputable def averagePayoff (δ : ℝ) (u : ℕ → ℝ) : EReal :=
  limsup (fun T => (((1 - δ) * ∑ t ∈ range T, δ ^ t * u t : ℝ) : EReal)) atTop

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

/-- If `w` is bounded below, and one period of `u` followed by next period's `w` is never worth more
than `w` today, then the whole stream `u` is worth at most `w` at the start. -/
theorem averagePayoff_le {u w : ℕ → ℝ} {m : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hstep : ∀ t, (1 - δ) * u t + δ * w (t + 1) ≤ w t) (hw : ∀ t, m ≤ w t) :
    averagePayoff δ u ≤ (w 0 : ℝ) := by
  have hsum : ∀ T, (1 - δ) * ∑ t ∈ range T, δ ^ t * u t + δ ^ T * w T ≤ w 0 := by
    intro T
    induction T with
    | zero => simp only [range_zero, sum_empty, mul_zero, pow_zero, one_mul, zero_add, le_refl]
    | succ T ih =>
      have h := mul_le_mul_of_nonneg_left (hstep T) (pow_nonneg hδ0 T)
      rw [sum_range_succ, pow_succ]
      linarith
  have hlim : Tendsto (fun T : ℕ => ((w 0 - δ ^ T * m : ℝ) : EReal)) atTop (nhds (w 0 : ℝ)) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const m).const_sub (w 0)
    rw [zero_mul, sub_zero] at h
    exact (continuous_coe_real_ereal.tendsto _).comp h
  refine (limsup_le_limsup (Eventually.of_forall fun T => ?_)).trans hlim.limsup_eq.le
  have h := mul_le_mul_of_nonneg_left (hw T) (pow_nonneg hδ0 T)
  exact EReal.coe_le_coe_iff.mpr (by linarith [hsum T])

/-- The value of getting `d` in the first period and `p` in every later one. -/
theorem averagePayoff_eq {u : ℕ → ℝ} {d p : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h0 : u 0 = d) (hu : ∀ t, u (t + 1) = p) :
    averagePayoff δ u = ((1 - δ) * d + δ * p : ℝ) := by
  have hsum : ∀ T, (1 - δ) * ∑ t ∈ range (T + 1), δ ^ t * u t =
      (1 - δ) * d + δ * p - δ ^ T * (δ * p) := by
    intro T
    induction T with
    | zero =>
      rw [zero_add, sum_range_one, h0]
      ring
    | succ T ih =>
      rw [sum_range_succ, mul_add, ih, hu]
      ring
  have hlim : Tendsto (fun T => (1 - δ) * ∑ t ∈ range T, δ ^ t * u t) atTop
      (nhds ((1 - δ) * d + δ * p)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [hsum]
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const (δ * p)).const_sub
      ((1 - δ) * d + δ * p)
    rwa [zero_mul, sub_zero] at h
  exact ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq

/-- A stream that never pays more than `M` after the first period is worth at most its first payoff
followed by `M`. -/
theorem averagePayoff_le_of_le {u : ℕ → ℝ} {M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hu : ∀ t, u (t + 1) ≤ M) : averagePayoff δ u ≤ ((1 - δ) * u 0 + δ * M : ℝ) := by
  refine averagePayoff_le (m := min ((1 - δ) * u 0 + δ * M) M)
    (w := fun t => if t = 0 then (1 - δ) * u 0 + δ * M else M) hδ0 hδ1 (fun t => ?_) (fun t => ?_)
  · rw [ite_eq_right (Nat.succ_ne_zero t)]
    cases t with
    | zero => exact le_rfl
    | succ t =>
      rw [ite_eq_right (Nat.succ_ne_zero t)]
      linarith [mul_le_mul_of_nonneg_left (hu t) (sub_nonneg.mpr hδ1.le)]
  · split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- The value of getting `d`, then `e`, and then `p` in every later period. -/
theorem averagePayoff_eq_of_two {u : ℕ → ℝ} {d e p : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h0 : u 0 = d) (h1 : u 1 = e) (hu : ∀ t, u (t + 2) = p) :
    averagePayoff δ u = ((1 - δ) * d + δ * ((1 - δ) * e + δ * p) : ℝ) := by
  have hsum : ∀ T, (1 - δ) * ∑ t ∈ range (T + 2), δ ^ t * u t =
      (1 - δ) * d + δ * ((1 - δ) * e + δ * p) - δ ^ T * (δ ^ 2 * p) := by
    intro T
    induction T with
    | zero =>
      rw [zero_add, sum_range_succ, sum_range_one, h0, h1]
      ring
    | succ T ih =>
      rw [show T + 1 + 2 = T + 2 + 1 from rfl, sum_range_succ, mul_add, ih, hu]
      ring
  have hlim : Tendsto (fun T => (1 - δ) * ∑ t ∈ range T, δ ^ t * u t) atTop
      (nhds ((1 - δ) * d + δ * ((1 - δ) * e + δ * p))) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    simp only [hsum]
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const (δ ^ 2 * p)).const_sub
      ((1 - δ) * d + δ * ((1 - δ) * e + δ * p))
    rwa [zero_mul, sub_zero] at h
  exact ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq

/-- When payoffs are bounded above, the discounted averages converge in the extended reals, so
`averagePayoff` is their limit and not just an upper bound. -/
theorem tendsto_averagePayoff {u : ℕ → ℝ} {M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hu : ∀ t, u t ≤ M) :
    Tendsto (fun T => (((1 - δ) * ∑ t ∈ range T, δ ^ t * u t : ℝ) : EReal)) atTop
      (nhds (averagePayoff δ u)) := by
  set f : ℕ → ℝ := fun T => (1 - δ) * ∑ t ∈ range T, δ ^ t * u t with hf
  -- Paying the bound `M` from period `T` on makes the averages decreasing in `T`.
  have hanti : Antitone fun T => ((f T + δ ^ T * M : ℝ) : EReal) := by
    refine antitone_nat_of_succ_le fun T => EReal.coe_le_coe_iff.mpr ?_
    have h := mul_le_mul_of_nonneg_left (hu T)
      (mul_nonneg (sub_nonneg.mpr hδ1.le) (pow_nonneg hδ0 T))
    simp only [hf, sum_range_succ, pow_succ]
    linarith
  have hzero : Tendsto (fun T : ℕ => ((-(δ ^ T * M) : ℝ) : EReal)) atTop
      (nhds ((0 : ℝ) : EReal)) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const M).neg
    rw [zero_mul, neg_zero] at h
    exact (continuous_coe_real_ereal.tendsto _).comp h
  have hadd := (EReal.continuousAt_add
    (p := (⨅ T, ((f T + δ ^ T * M : ℝ) : EReal), ((0 : ℝ) : EReal)))
    (Or.inr (EReal.coe_ne_bot 0)) (Or.inr (EReal.coe_ne_top 0))).tendsto.comp
      ((tendsto_atTop_iInf hanti).prodMk_nhds hzero)
  have hlim : Tendsto (fun T => (f T : EReal)) atTop
      (nhds ((⨅ T, ((f T + δ ^ T * M : ℝ) : EReal)) + ((0 : ℝ) : EReal))) := by
    refine hadd.congr fun T => ?_
    change ((f T + δ ^ T * M : ℝ) : EReal) + ((-(δ ^ T * M) : ℝ) : EReal) = _
    rw [← EReal.coe_add, add_neg_cancel_right]
  have heq : averagePayoff δ u = _ := hlim.limsup_eq
  rwa [heq]

/-- If the same profile is played in every period, its payoffs are the values. -/
theorem value_of_constant {G : StrategicGame ι A ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i, RepeatedStrategy A i} {c : ∀ i, A i} (hplay : ∀ t, play σ [] t = c) (i : ι) :
    value G δ σ [] i = (G.payoff i c : ℝ) := by
  rw [value, averagePayoff_eq (u := fun t => G.payoff i (play σ [] t)) hδ0 hδ1
    (congrArg _ (hplay 0)) fun t => congrArg _ (hplay (t + 1))]
  congr 1
  ring

end Leancollusion
