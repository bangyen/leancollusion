/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.OptimalPunishment
public import Leancollusion.Payoffs
public import Leancollusion.TargetedPunishment
import Mathlib.Tactic

/-!
# Theorem 10: five firms also reach the limit

Theorem 6 gives a limit that no strategies can beat, and reaches it with at least six firms. Here
five firms reach it too, at `4 / 9`, with a two-period punishment that depends on who cheated.

In units of `(a - k) / b`, the cheater first produces `2 / 15` and every other firm `1 / 4`, which
puts the price below cost. Then the cheater produces nothing and every other firm `1 / 6`. After
that, everyone returns to collusion. At `4 / 9` this holds the cheater to exactly zero.

## Definitions

* `fivePath`: collusion, and the two-period punishment of each firm.
* `fiveValue`: each firm's value along those paths.

## Theorems

* `five_isSubgamePerfect`: the punishment works from `4 / 9` up.
* `collusion_sustainable_iff_of_five_le`: the exact threshold with at least five firms.

## References

* Dilip Abreu (1988), *On the Theory of Infinitely Repeated Games with Discounting*, Econometrica
  56(2), 383-396.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- Collude, and after a departure by firm `i` punish it for two periods before colluding again. -/
noncomputable def fivePath (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) :
    Option (Fin 5) → ℕ → Fin 5 → {q : ℝ // 0 ≤ q}
  | none, _ => collusiveProfile 5 a b k hb hk
  | some i, 0 => Function.update (uniformProfile 5 (scaled a b k hb hk (1 / 4) (by norm_num))) i
      (scaled a b k hb hk (2 / 15) (by norm_num))
  | some i, 1 => Function.update (uniformProfile 5 (scaled a b k hb hk (1 / 6) (by norm_num))) i
      (scaled a b k hb hk 0 le_rfl)
  | some _, _ + 2 => collusiveProfile 5 a b k hb hk

/-- Each firm's value from a given period of a path on. -/
noncomputable def fiveValue (a b k δ : ℝ) : Option (Fin 5) → ℕ → Fin 5 → ℝ
  | none, _, _ => (a - k) ^ 2 / b * (1 / 20)
  | some i, 0, j => if j = i then
        (a - k) ^ 2 / b * ((1 - δ) * (-4 / 225) + δ * (δ * (1 / 20)))
      else (a - k) ^ 2 / b * ((1 - δ) * (-1 / 30) + δ * ((1 - δ) * (1 / 18) + δ * (1 / 20)))
  | some i, 1, j => if j = i then (a - k) ^ 2 / b * (δ * (1 / 20))
      else (a - k) ^ 2 / b * ((1 - δ) * (1 / 18) + δ * (1 / 20))
  | some _, _ + 2, _ => (a - k) ^ 2 / b * (1 / 20)

/-- Five firms can share the monopoly output in a subgame-perfect equilibrium whenever
`4 / 9 ≤ δ`. -/
theorem five_isSubgamePerfect (hb : 0 < b) (hk : k ≤ a) (hδ : 4 / 9 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect (game 5 a b k) δ (simpleStrategy (fivePath a b k hb hk)) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hδ' : 0 ≤ 1 - δ := by linarith
  set u := (a - k) ^ 2 / b with hu
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg _) hb.le
  have hcoll : ∀ j, (game 5 a b k).payoff j (collusiveProfile 5 a b k hb hk) = u * (1 / 20) := by
    intro j
    rw [collusiveProfit_eq, collusiveProfit, hu]
    push_cast
    field_simp
    ring
  -- Every constraint below is a multiple of `1 - δ` and `u`.
  have hslack : ∀ {c : ℝ}, 0 ≤ c → 0 ≤ (1 - δ) * u * c := fun hc =>
    mul_nonneg (mul_nonneg hδ' hu0) hc
  have hsq : 4 / 9 * δ ≤ δ ^ 2 := by nlinarith
  refine simpleStrategy_isSubgamePerfect _ hδ0 hδ1 (W := fiveValue a b k δ) ?_ ?_ ?_
  · rintro (_ | i) (_ | _ | t) j <;> simp only [fiveValue, fivePath, hcoll, ← hu]
    · ring
    · ring
    · ring
    · by_cases hij : j = i
      · subst hij
        rw [cheater_payoff, ite_eq_left rfl, ite_eq_left rfl, hu]
        simp only [scaled]
        push_cast
        field_simp
        ring
      · rw [other_eq_update _ _ hij, other_payoff _ _ _ hij, ite_eq_right hij, ite_eq_right hij, hu]
        simp only [scaled]
        push_cast
        field_simp
        ring
    · by_cases hij : j = i
      · subst hij
        rw [cheater_payoff, ite_eq_left rfl, hu]
        simp only [scaled]
        ring
      · rw [other_eq_update _ _ hij, other_payoff _ _ _ hij, ite_eq_right hij, hu]
        simp only [scaled]
        push_cast
        field_simp
        ring
    · ring
  · refine fun j => ⟨u, ?_⟩
    have hbound : ∀ {c : ℝ}, |c| ≤ 1 → |u * c| ≤ u := fun hc => by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_of_le_one_right hu0 hc
    have hsq1 : δ ^ 2 ≤ δ := by nlinarith
    rintro (_ | i) (_ | _ | t) <;> simp only [fiveValue, ← hu] <;> try split_ifs
    all_goals
      refine hbound (abs_le.mpr ⟨?_, ?_⟩) <;> nlinarith
  · have hcollude : ∀ j x, (1 - δ) * (game 5 a b k).payoff j
        (Function.update (collusiveProfile 5 a b k hb hk) j x) +
          δ * fiveValue a b k δ (some j) 0 j ≤ u * (1 / 20) := by
      intro j x
      have hle := deviation_le hb hk j x
      have hD : deviationProfit 5 a b k = u * (9 / 100) := by
        rw [deviationProfit, hu]
        push_cast
        field_simp
        ring
      rw [hD] at hle
      simp only [fiveValue, ← hu, ite_true]
      have hs := hslack (mul_nonneg (sub_nonneg.mpr hδ) (by linarith : 0 ≤ δ / 20 + 9 / 100))
      linarith [mul_le_mul_of_nonneg_left hle hδ']
    rintro (_ | i) (_ | _ | t) j x
    · exact hcollude j x
    · exact hcollude j x
    · exact hcollude j x
    · by_cases hij : j = i
      · subst hij
        simp only [fivePath, Function.update_idem, cheater_payoff, fiveValue, ← hu, ite_true]
        have hle := reply_le (a := a) (k := k) hb 1 x.val
        rw [← hu] at hle
        have hv : 0 ≤ u * ((1 - δ) * (-4 / 225) + δ * (δ * (1 / 20))) :=
          mul_nonneg hu0 (by nlinarith)
        have hle' : x.val * (a - b * (((5 : ℕ) - 1 : ℝ) *
            (scaled a b k hb hk (1 / 4) (by norm_num)).val + x.val) - k) ≤ 0 := by
          refine le_trans (le_of_eq ?_) (hle.trans (by norm_num))
          simp only [scaled]
          push_cast
          ring
        linarith [mul_nonneg hδ' (neg_nonneg.mpr hle'), mul_nonneg hδ' hv]
      · simp only [fivePath, other_payoff _ _ _ hij, fiveValue, ← hu, ite_true, ite_eq_right hij]
        have hle := reply_le (a := a) (k := k) hb (3 / 4 + 2 / 15) x.val
        rw [← hu] at hle
        have hle' : x.val * (a - b * (((5 : ℕ) - 2 : ℝ) *
            (scaled a b k hb hk (1 / 4) (by norm_num)).val +
              (scaled a b k hb hk (2 / 15) (by norm_num)).val + x.val) - k) ≤ u * (49 / 14400) := by
          refine le_trans (le_of_eq ?_) (hle.trans (le_of_eq (by ring)))
          simp only [scaled]
          push_cast
          ring
        have hs := hslack (c := δ / 18 + δ ^ 2 / 20 + 4 * δ / 225 - 1 / 30 - 49 / 14400)
          (by linarith)
        linarith [mul_le_mul_of_nonneg_left hle' hδ']
    · by_cases hij : j = i
      · subst hij
        simp only [fivePath, Function.update_idem, cheater_payoff, fiveValue, ← hu, ite_true]
        have hle := reply_le (a := a) (k := k) hb (2 / 3) x.val
        rw [← hu] at hle
        have hle' : x.val * (a - b * (((5 : ℕ) - 1 : ℝ) *
            (scaled a b k hb hk (1 / 6) (by norm_num)).val + x.val) - k) ≤ u * (1 / 36) := by
          refine le_trans (le_of_eq ?_) (hle.trans (le_of_eq (by ring)))
          simp only [scaled]
          push_cast
          ring
        have hs := hslack (c := (δ + δ ^ 2) / 20 + 4 * δ / 225 - 1 / 36) (by linarith)
        linarith [mul_le_mul_of_nonneg_left hle' hδ']
      · simp only [fivePath, other_payoff _ _ _ hij, fiveValue, ← hu, ite_true, ite_eq_right hij]
        have hle := reply_le (a := a) (k := k) hb (1 / 2) x.val
        rw [← hu] at hle
        have hle' : x.val * (a - b * (((5 : ℕ) - 2 : ℝ) *
            (scaled a b k hb hk (1 / 6) (by norm_num)).val +
              (scaled a b k hb hk 0 le_rfl).val + x.val) - k) ≤ u * (1 / 16) := by
          refine le_trans (le_of_eq ?_) (hle.trans (le_of_eq (by ring)))
          simp only [scaled]
          push_cast
          ring
        have hs := hslack (c := 1 / 18 - 1 / 16 + (δ + δ ^ 2) / 20 + 4 * δ / 225) (by linarith)
        linarith [mul_le_mul_of_nonneg_left hle' hδ']
    · exact hcollude j x

/-- **Theorem 10:** with at least five firms, some subgame-perfect equilibrium shares the monopoly
output in every period iff `((n - 1) / (n + 1)) ^ 2 ≤ δ`. -/
theorem collusion_sustainable_iff_of_five_le (hb : 0 < b) (hk : k < a) (hn : 5 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∃ σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i,
      IsSubgamePerfect (game n a b k) δ σ ∧
        ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) ↔ leastDiscount n ≤ δ := by
  rcases hn.eq_or_lt with rfl | hn
  · refine ⟨fun ⟨σ, hσ, hplay⟩ =>
      leastDiscount_le_of_isRepeatedNash hb hk (by omega) hδ0 hδ1
        hσ.isRepeatedNash hplay, fun h => ?_⟩
    have h49 : leastDiscount 5 = 4 / 9 := by norm_num [leastDiscount]
    exact ⟨_, five_isSubgamePerfect hb hk.le (h49 ▸ h) hδ1, play_simpleStrategy _⟩
  · exact collusion_sustainable_iff hb hk hn hδ0 hδ1

end Leancollusion
