/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.MonopolyGap
import Mathlib.Tactic

/-!
# Theorem 15: firms with different costs

The linear Cournot game where firm `i` has its own marginal cost `k i`. It has exactly one pure Nash
equilibrium, whatever the costs. If every firm is efficient enough to produce, the equilibrium has a
closed form, and its price depends only on the average cost.

So the average cost is enough to find the Nash price, the zero of the markup screen. It is not
enough for the other end of the scale, since a joint monopoly would use only the cheapest firm. If
some firm is too inefficient to produce, there is still an equilibrium, but no closed form is given.

## Definitions

* `unequalGame`: the Cournot game with a marginal cost for each firm.
* `unequalQuantity`: a firm's equilibrium quantity when every firm produces.
* `averageCost`: the mean marginal cost.

## Theorems

* `unequalGame_const`: with equal costs this is the game used in the other files.
* `slope_of_no_gain`: first-order conditions for a concave quadratic on a half-line.
* `best_output_iff`: the best output for a given residual demand.
* `unequal_payoff_update`: profit after a unilateral deviation.
* `unequal_isNash_iff_firstOrder`: equilibrium in terms of first-order conditions.
* `unequal_isNash_unique`: two Nash equilibria are equal.
* `unequal_existsUnique_isNash`: there is exactly one, for any costs.
* `sum_unequalQuantity`: total output, from the average cost.
* `unequal_isNash`: the closed form is an equilibrium.
* `unequal_isNash_iff`: and the only one.

## References

* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 5.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n : ℕ} {a b : ℝ} {k : Fin n → ℝ}

/-- The linear Cournot game where firm `i` has marginal cost `k i`. -/
def unequalGame (n : ℕ) (a b : ℝ) (k : Fin n → ℝ) :
    StrategicGame (Fin n) (fun _ => {q : ℝ // 0 ≤ q}) ℝ where
  payoff i q := profit a b (k i) i fun j => (q j).val

/-- Firm `i`'s equilibrium quantity when every firm produces. -/
noncomputable def unequalQuantity (n : ℕ) (a b : ℝ) (k : Fin n → ℝ) (i : Fin n) : ℝ :=
  (a - ((n : ℝ) + 1) * k i + ∑ j, k j) / (b * ((n : ℝ) + 1))

/-- The mean marginal cost. -/
noncomputable def averageCost (n : ℕ) (k : Fin n → ℝ) : ℝ := (∑ j, k j) / n

/-- With equal costs this is MathEconLib's game. -/
theorem unequalGame_const (n : ℕ) (a b c : ℝ) : unequalGame n a b (fun _ => c) = game n a b c := rfl

/-- First-order conditions for a concave quadratic on a half-line: if no step `t ≥ -q` gains, the
slope `d` at `q` is nonpositive, and it is zero unless `q` is at the boundary. -/
theorem slope_of_no_gain {b d q : ℝ} (hb : 0 < b) (hq : 0 ≤ q)
    (h : ∀ t, -q ≤ t → t * d ≤ b * t ^ 2) : d ≤ 0 ∧ (q = 0 ∨ d = 0) := by
  have hhalf : d = 2 * b * (d / (2 * b)) := by field_simp
  have hle : d ≤ 0 := by
    by_contra hd
    have ht : 0 < d / (2 * b) := div_pos (not_le.mp hd) (by linarith)
    have := h _ (by linarith)
    nlinarith [mul_pos hb (mul_pos ht ht)]
  refine ⟨hle, hq.eq_or_lt.imp Eq.symm fun hq => ?_⟩
  by_contra hd
  have hd : d < 0 := lt_of_le_of_ne hle hd
  have ht : max (-q) (d / (2 * b)) < 0 :=
    max_lt (by linarith) (div_neg_of_neg_of_pos hd (by linarith))
  have hdt : d ≤ 2 * b * max (-q) (d / (2 * b)) :=
    hhalf.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  have := h _ (le_max_left (-q) (d / (2 * b)))
  nlinarith [mul_pos hb (mul_pos_of_neg_of_neg ht ht), mul_le_mul_of_nonpos_left hdt ht.le]

/-- An output `s` is the best one, when it leaves a margin of `d` and each further unit lowers the
margin by `b`, iff it satisfies the first-order condition. -/
theorem best_output_iff {b d s : ℝ} (hb : 0 < b) (hs : 0 ≤ s) :
    (∀ x, 0 ≤ x → x * (d - b * (x - s)) ≤ s * d) ↔ b * s = max 0 d := by
  have hbs := mul_nonneg hb.le hs
  constructor
  · intro h
    have h := slope_of_no_gain (d := d - b * s) hb hs fun t ht => by
      linarith [h (s + t) (by linarith)]
    rcases h.2 with h0 | h0
    · rw [h0, mul_zero, max_eq_left]
      have := h.1
      rw [h0] at this
      linarith
    · rw [max_eq_right (by linarith)]
      linarith
  · intro h x hx
    have hsq := mul_nonneg hb.le (sq_nonneg (x - s))
    rcases le_total d 0 with hd | hd
    · rw [max_eq_left hd] at h
      have hs0 : s = 0 := (mul_eq_zero.1 h).resolve_left hb.ne'
      rw [hs0] at hsq ⊢
      linarith [mul_nonpos_of_nonneg_of_nonpos hx hd]
    · rw [max_eq_right hd] at h
      linear_combination hsq + (s - x) * h

/-- Firm `i`'s profit after it switches to `x` and its rivals keep their quantities. -/
theorem unequal_payoff_update (q : Fin n → {q : ℝ // 0 ≤ q}) (i : Fin n) (x : {q : ℝ // 0 ≤ q}) :
    (unequalGame n a b k).payoff i (Function.update q i x) =
      x.val * (a - b * (∑ j, (q j).val - (q i).val + x.val) - k i) := by
  have h : (unequalGame n a b k).payoff i (Function.update q i x) =
      profit a b (k i) i (Function.update (fun j => (q j).val) i x.val) :=
    congrArg (profit a b (k i) i)
      (funext (Function.apply_update (fun _ (y : {q : ℝ // 0 ≤ q}) => y.val) q i x))
  rw [h, profit_update]

/-- A profile is a Nash equilibrium iff total output fixes each firm's quantity in this way. -/
theorem unequal_isNash_iff_firstOrder (hb : 0 < b) (q : Fin n → {q : ℝ // 0 ≤ q}) :
    (unequalGame n a b k).IsNash q ↔
      ∀ i, b * (q i).val = max 0 (a - k i - b * ∑ j, (q j).val) := by
  rw [StrategicGame.isNash_iff]
  refine forall_congr' fun i => ?_
  rw [← best_output_iff hb (q i).property, Subtype.forall]
  refine forall₂_congr fun x hx => ?_
  rw [unequal_payoff_update]
  change x * (a - b * (∑ j, (q j).val - (q i).val + x) - k i) ≤
    (q i).val * (a - b * ∑ j, (q j).val - k i) ↔ _
  constructor <;> intro h <;> linarith

/-- The game has at most one pure Nash equilibrium, for any costs. -/
theorem unequal_isNash_unique (hb : 0 < b) {q r : Fin n → {q : ℝ // 0 ≤ q}}
    (hq : (unequalGame n a b k).IsNash q) (hr : (unequalGame n a b k).IsNash r) : q = r := by
  -- Total output solves an equation with an increasing and a decreasing side.
  have key : ∀ {s t : Fin n → {q : ℝ // 0 ≤ q}}, (unequalGame n a b k).IsNash s →
      (unequalGame n a b k).IsNash t → ∑ j, (s j).val ≤ ∑ j, (t j).val := by
    intro s t hs ht
    by_contra hlt
    have hlt := not_le.mp hlt
    have hle : b * ∑ j, (s j).val ≤ b * ∑ j, (t j).val := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [(unequal_isNash_iff_firstOrder hb s).1 hs j, (unequal_isNash_iff_firstOrder hb t).1 ht j]
      exact max_le_max le_rfl (by linarith [mul_lt_mul_of_pos_left hlt hb])
    exact not_le.mpr hlt (le_of_mul_le_mul_left hle hb)
  have hsum := le_antisymm (key hq hr) (key hr hq)
  funext i
  apply Subtype.ext
  refine mul_left_cancel₀ hb.ne' ?_
  rw [(unequal_isNash_iff_firstOrder hb q).1 hq i, (unequal_isNash_iff_firstOrder hb r).1 hr i,
    hsum]

/-- **Theorem 15:** the game has exactly one pure Nash equilibrium, for any costs. Some firms may
produce nothing in it. -/
theorem unequal_existsUnique_isNash (hb : 0 < b) (k : Fin n → ℝ) :
    ∃! q : Fin n → {q : ℝ // 0 ≤ q}, (unequalGame n a b k).IsNash q := by
  -- Total output is where the firms' best replies add up to it.
  have hM : 0 ≤ (∑ i, max 0 (a - k i)) / b :=
    div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) hb.le
  obtain ⟨Q, hQ, hsum⟩ : ∃ Q ∈ Set.Icc 0 ((∑ i, max 0 (a - k i)) / b),
      b * Q - ∑ i, max 0 (a - k i - b * Q) = 0 := by
    refine intermediate_value_Icc hM (by fun_prop) ⟨?_, ?_⟩
    · simp only [mul_zero, zero_sub, neg_nonpos]
      exact Finset.sum_nonneg fun _ _ => le_max_left _ _
    · rw [mul_div_cancel₀ _ hb.ne', sub_nonneg]
      exact Finset.sum_le_sum fun i _ =>
        max_le_max le_rfl (sub_le_self _ (Finset.sum_nonneg fun _ _ => le_max_left _ _))
  suffices h : (unequalGame n a b k).IsNash fun i =>
      ⟨max 0 (a - k i - b * Q) / b, div_nonneg (le_max_left _ _) hb.le⟩ from
    ⟨_, h, fun r hr => unequal_isNash_unique hb hr h⟩
  have htotal : ∑ j, max 0 (a - k j - b * Q) / b = Q := by
    rw [← Finset.sum_div, div_eq_iff hb.ne']
    linarith
  refine (unequal_isNash_iff_firstOrder hb _).2 fun i => ?_
  change b * (max 0 (a - k i - b * Q) / b) =
    max 0 (a - k i - b * ∑ j, max 0 (a - k j - b * Q) / b)
  rw [htotal, mul_div_cancel₀ _ hb.ne']

/-- Total equilibrium output depends only on the average cost. -/
theorem sum_unequalQuantity (hb : 0 < b) (hn : 0 < n) :
    ∑ i, unequalQuantity n a b k i = nashTotalQuantity n a b (averageCost n k) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [unequalQuantity, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold nashTotalQuantity symmetricQuantity averageCost
  field_simp
  ring

/-- If the closed form is nonnegative for every firm, it is a Nash equilibrium. -/
theorem unequal_isNash (hb : 0 < b) (h0 : ∀ i, 0 ≤ unequalQuantity n a b k i) :
    (unequalGame n a b k).IsNash fun i => ⟨unequalQuantity n a b k i, h0 i⟩ := by
  refine (unequal_isNash_iff_firstOrder hb _).2 fun i => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hfoc : a - k i - b * ∑ j, unequalQuantity n a b k j = b * unequalQuantity n a b k i := by
    rw [sum_unequalQuantity hb i.pos]
    unfold nashTotalQuantity symmetricQuantity averageCost unequalQuantity
    field_simp
    ring
  change _ = max 0 (a - k i - b * ∑ j, unequalQuantity n a b k j)
  rw [hfoc, max_eq_right (mul_nonneg hb.le (h0 i))]

/-- When every firm produces, the closed form is the only pure Nash equilibrium. -/
theorem unequal_isNash_iff (hb : 0 < b) (h0 : ∀ i, 0 ≤ unequalQuantity n a b k i)
    (q : Fin n → {q : ℝ // 0 ≤ q}) :
    (unequalGame n a b k).IsNash q ↔ q = fun i => ⟨unequalQuantity n a b k i, h0 i⟩ :=
  ⟨fun hq => unequal_isNash_unique hb hq (unequal_isNash hb h0), fun h => h ▸ unequal_isNash hb h0⟩

end Leancollusion
