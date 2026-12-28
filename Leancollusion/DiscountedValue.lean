/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Discounted values of streams of payoffs

Payoffs that are unbounded below can make a discounted sum diverge to `-∞`, so values are extended
reals. A value is the limit superior of the discounted averages over the first `T` periods. When
payoffs are bounded above it is an actual limit (`tendsto_averagePayoff`). When there is no limit,
the limit superior reads both the agreed play and a departure as favourably as possible.

## Definitions

* `averagePayoff`: the normalized discounted value of a stream of payoffs.

## Theorems

* `averagePayoff_le`: a bound on a stream's value from one-period inequalities.
* `averagePayoff_le_of_le`: a bound from the first payoff and a bound on the rest.
* `averagePayoff_eq`: the value of a stream that is constant after the first period.
* `tendsto_averagePayoff`: with payoffs bounded above, the value is a limit.
* `average_succ`: a discounted average, split into the first period and the rest.
* `le_averagePayoff`: a lower bound from the first payoff and a bound on the rest.
* `averagePayoff_succ`: the value from the first payoff and the value of the rest.
* `averagePayoff_eq_of_switch`: the value of a stream that changes once.
* `averagePayoff_eq_of_recursion`: the value of a stream from its period-by-period recursion.
-/

@[expose] public section

namespace Leancollusion

open Filter Finset

variable {δ : ℝ}

/-- The discounted value of a stream of payoffs, normalized by `1 - δ`. It is meant for
`0 ≤ δ < 1`, which the theorems assume. -/
noncomputable def averagePayoff (δ : ℝ) (u : ℕ → ℝ) : EReal :=
  limsup (fun T => (((1 - δ) * ∑ t ∈ range T, δ ^ t * u t : ℝ) : EReal)) atTop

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

/-- The discounted average over `T + 1` periods, split into the first period and the rest. -/
theorem average_succ (δ : ℝ) (u : ℕ → ℝ) (T : ℕ) :
    (1 - δ) * ∑ t ∈ range (T + 1), δ ^ t * u t =
      (1 - δ) * u 0 + δ * ((1 - δ) * ∑ t ∈ range T, δ ^ t * u (t + 1)) := by
  have hterm : ∀ t, δ ^ (t + 1) * u (t + 1) = δ * (δ ^ t * u (t + 1)) := fun t => by ring
  rw [sum_range_succ', sum_congr rfl fun t _ => hterm t, ← mul_sum, pow_zero, one_mul]
  ring

/-- A lower bound on the value of the rest bounds the value of the stream. -/
theorem le_averagePayoff {u : ℕ → ℝ} {v : ℝ} (hδ0 : 0 ≤ δ)
    (hv : (v : EReal) ≤ averagePayoff δ fun t => u (t + 1)) :
    (((1 - δ) * u 0 + δ * v : ℝ) : EReal) ≤ averagePayoff δ u := by
  rcases hδ0.eq_or_lt with rfl | hδ0
  · have h := (limsup_nat_add (fun T => (((1 - 0) * ∑ t ∈ range T, (0 : ℝ) ^ t * u t : ℝ) :
      EReal)) 1).symm
    simp only [average_succ, zero_mul, add_zero, limsup_const] at h ⊢
    exact h.ge
  by_contra hlt
  obtain ⟨z, hz, hzv⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
  have hzv := EReal.coe_lt_coe_iff.mp hzv
  have hev := (tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hz)
  have hle : averagePayoff δ (fun t => u (t + 1)) ≤ (((z - (1 - δ) * u 0) / δ : ℝ) : EReal) := by
    refine limsup_le_of_le (h := hev.mono fun T hT => EReal.coe_le_coe_iff.mpr ?_)
    have hT := EReal.coe_lt_coe_iff.mp hT
    rw [average_succ] at hT
    rw [le_div_iff₀ hδ0]
    linarith
  have hvz := EReal.coe_le_coe_iff.mp (hv.trans hle)
  rw [le_div_iff₀ hδ0] at hvz
  linarith

/-- The value of a stream is its first payoff and the value of the rest, weighted by `1 - δ` and
`δ`. -/
theorem averagePayoff_succ {u : ℕ → ℝ} {v : ℝ} (hδ0 : 0 ≤ δ)
    (hv : averagePayoff δ (fun t => u (t + 1)) = v) :
    averagePayoff δ u = ((1 - δ) * u 0 + δ * v : ℝ) := by
  have hshift : averagePayoff δ u =
      limsup (fun T => (((1 - δ) * ∑ t ∈ range (T + 1), δ ^ t * u t : ℝ) : EReal)) atTop :=
    (limsup_nat_add (fun T => (((1 - δ) * ∑ t ∈ range T, δ ^ t * u t : ℝ) : EReal)) 1).symm
  simp only [average_succ] at hshift
  rw [hshift]
  rcases hδ0.eq_or_lt with rfl | hδ0
  · simp only [zero_mul, add_zero, limsup_const]
  refine le_antisymm ?_ ?_
  · by_contra hlt
    obtain ⟨z, hz, hzl⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
    have hz := EReal.coe_lt_coe_iff.mp hz
    have hgap : averagePayoff δ (fun t => u (t + 1)) < ((z - (1 - δ) * u 0) / δ : ℝ) := by
      rw [hv]
      refine EReal.coe_lt_coe_iff.mpr ?_
      rw [lt_div_iff₀ hδ0]
      linarith
    refine not_le.mpr hzl (limsup_le_of_le
      (h := (eventually_lt_of_limsup_lt hgap).mono fun T hT => ?_))
    have hT := EReal.coe_lt_coe_iff.mp hT
    rw [lt_div_iff₀ hδ0] at hT
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  · have h := le_averagePayoff (u := u) hδ0.le hv.ge
    rw [hshift] at h
    exact h

/-- The value of getting `d` for `L` periods and `p` ever after. -/
theorem averagePayoff_eq_of_switch {u : ℕ → ℝ} {d p : ℝ} {L : ℕ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hd : ∀ t < L, u t = d) (hp : ∀ t, u (L + t) = p) :
    averagePayoff δ u = ((1 - δ ^ L) * d + δ ^ L * p : ℝ) := by
  induction L generalizing u with
  | zero =>
    have h := averagePayoff_eq hδ0 hδ1 (by simpa only [Nat.zero_add] using hp 0)
      fun t => by simpa only [Nat.zero_add] using hp (t + 1)
    rw [h]
    congr 1
    ring
  | succ L ih =>
    have hnext := ih (u := fun t => u (t + 1)) (fun t ht => hd (t + 1) (by omega))
      (fun t => by simpa only [Nat.add_right_comm, Nat.add_assoc] using hp t)
    rw [averagePayoff_succ hδ0 hnext, hd 0 (by omega)]
    congr 1
    ring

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

end Leancollusion
