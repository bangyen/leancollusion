/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import Leancollusion.Basic

/-!
# Theorem 1: the Cournot-Nash equilibrium

The linear Cournot game has exactly one pure Nash equilibrium, in which every firm produces
`(a - c) / (b * (n + 1))`.

## Main statements

* `cournotNash_symmetric`: that profile is a Nash equilibrium.
* `cournotNash_unique`: it is the only one, among all profiles and not just symmetric ones.

## References

* Jean Tirole (1988), *The Theory of Industrial Organization*, Ch. 5.
-/

open scoped BigOperators

namespace Leancollusion

/-- The symmetric Cournot-Nash quantity (Tirole 1988, Ch. 5). -/
noncomputable def nashQuantity (n : ℕ) (a b c : ℝ) : ℝ :=
  (a - c) / (b * ((n : ℝ) + 1))

theorem nashQuantity_pos (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hca : c < a) :
    0 < nashQuantity n a b c := by
  unfold nashQuantity
  apply div_pos
  · linarith
  · have h1 : (0 : ℝ) < b := hb
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by
      have hN : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact mul_pos h1 h2

theorem nashQuantity_nonneg (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hca : c < a) :
    0 ≤ nashQuantity n a b c :=
  le_of_lt (nashQuantity_pos n a b c hb hca)

/-- The symmetric candidate profile. -/
noncomputable def nashProfile (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hca : c < a) :
    Fin n → { q : ℝ // 0 ≤ q } :=
  fun _ => ⟨nashQuantity n a b c, nashQuantity_nonneg n a b c hb hca⟩

@[simp]
theorem nashProfile_val (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hca : c < a)
    (i : Fin n) :
    ((nashProfile n a b c hb hca) i).val = nashQuantity n a b c := rfl

/-- Rivals' total output at the symmetric candidate. -/
theorem nashProfile_erase_sum (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hca : c < a) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ((nashProfile n a b c hb hca) j).val
      = ((n : ℝ) - 1) * nashQuantity n a b c := by
  simp only [nashProfile_val]
  exact sum_erase_const i _

/-- At the candidate, each firm's best-response formula returns the candidate
quantity (first-order condition of the concave profit). -/
theorem nashProfile_bestResponse (n : ℕ) (a b c : ℝ) (hb : 0 < b) :
    (a - c - b * (((n : ℝ) - 1) * nashQuantity n a b c)) / (2 * b)
      = nashQuantity n a b c := by
  unfold nashQuantity
  have h2bpos : (0 : ℝ) < 2 * b := by linarith
  have h2b : (2 : ℝ) * b ≠ 0 := ne_of_gt h2bpos
  have hbN : b * ((n : ℝ) + 1) ≠ 0 := ne_of_gt (by
    have h1 : (0 : ℝ) < b := hb
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by
      have hN : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact mul_pos h1 h2)
  field_simp
  ring

/-- Theorem 1 (existence): the symmetric profile is a Nash equilibrium.
(Tirole 1988, Ch. 5, Cournot-Nash equilibrium.) -/
theorem cournotNash_symmetric (n : ℕ) (a b c : ℝ) (hn : 0 < n) (hb : 0 < b)
    (hca : c < a) :
    (cournotGame n a b c hn).IsNash (nashProfile n a b c hb hca) := by
  rw [Econlib.GameTheory.StrategicGame.isNash_iff]
  intro i xi
  have hS := nashProfile_erase_sum n a b c hb hca i
  have hKval := nashProfile_bestResponse n a b c hb
  have hqpos := nashQuantity_pos n a b c hb hca
  have hquad := quad_max b hb
    (a - c - b * (((n : ℝ) - 1) * nashQuantity n a b c)) xi.val xi.property
  rw [show max 0 ((a - c - b * (((n : ℝ) - 1) * nashQuantity n a b c)) / (2 * b))
      = nashQuantity n a b c from by
    rw [hKval]
    exact max_eq_right (le_of_lt hqpos)] at hquad
  rw [payoff_eq_ownProfit, payoff_update_eq]
  simp only [nashProfile_val]
  have e1 : ownProfit n a b c (nashProfile n a b c hb hca) i (nashQuantity n a b c)
      = (a - c - b * (((n : ℝ) - 1) * nashQuantity n a b c)) * nashQuantity n a b c
        - b * (nashQuantity n a b c) ^ 2 := by
    unfold ownProfit
    rw [hS]
    ring
  have e2 : ownProfit n a b c (nashProfile n a b c hb hca) i xi.val
      = (a - c - b * (((n : ℝ) - 1) * nashQuantity n a b c)) * xi.val
        - b * xi.val ^ 2 := by
    unfold ownProfit
    rw [hS]
    ring
  rw [e1, e2]
  exact hquad

/-- At any Nash equilibrium, firm `i` best-responds to its rivals' total output. -/
theorem isNash_bestResponse (n : ℕ) (a b c : ℝ) (hn : 0 < n) (hb : 0 < b)
    (q : Fin n → { q : ℝ // 0 ≤ q }) (hNash : (cournotGame n a b c hn).IsNash q) (i : Fin n) :
    (q i).val = max 0 ((a - c - b * ∑ j ∈ Finset.univ.erase i, (q j).val) / (2 * b)) := by
  rw [Econlib.GameTheory.StrategicGame.isNash_iff] at hNash
  apply quad_max_unique b hb _ _ (q i).property
  have h := hNash i
    ⟨max 0 ((a - c - b * ∑ j ∈ Finset.univ.erase i, (q j).val) / (2 * b)), le_max_left _ _⟩
  rw [payoff_eq_ownProfit, payoff_update_eq] at h
  unfold ownProfit at h
  dsimp only at h
  linarith

/-- At any Nash equilibrium, every firm's quantity is fixed by total output alone, in the same
way for each. This is what rules out asymmetric equilibria. -/
theorem isNash_quantity_of_total (n : ℕ) (a b c : ℝ) (hn : 0 < n) (hb : 0 < b)
    (q : Fin n → { q : ℝ // 0 ≤ q }) (hNash : (cournotGame n a b c hn).IsNash q) (i : Fin n) :
    b * (q i).val = max 0 (a - c - b * ∑ j, (q j).val) := by
  have hBR := isNash_bestResponse n a b c hn hb q hNash i
  have h2b : (0 : ℝ) < 2 * b := by linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  set S := ∑ j ∈ Finset.univ.erase i, (q j).val
  rcases le_total ((a - c - b * S) / (2 * b)) 0 with h | h
  · rw [max_eq_left h] at hBR
    have hS : a - c - b * S ≤ 0 := by
      rw [div_le_iff₀ h2b] at h
      linarith
    rw [hBR, max_eq_left (by linarith)]
    ring
  · rw [max_eq_right h, eq_div_iff h2b.ne'] at hBR
    have hq : 0 ≤ b * (q i).val := mul_nonneg hb.le (q i).property
    rw [max_eq_right (by linarith)]
    linarith

/-- Theorem 1 (uniqueness): the symmetric profile is the only pure Nash equilibrium.
(Tirole 1988, Ch. 5.) -/
theorem cournotNash_unique (n : ℕ) (a b c : ℝ) (hn : 0 < n) (hb : 0 < b) (hca : c < a)
    (q : Fin n → { q : ℝ // 0 ≤ q }) (hNash : (cournotGame n a b c hn).IsNash q) :
    q = nashProfile n a b c hb hca := by
  have hq := isNash_quantity_of_total n a b c hn hb q hNash
  have hsum : b * ∑ j, (q j).val = n * max 0 (a - c - b * ∑ j, (q j).val) := by
    have h := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun j _ => hq j
    rwa [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  funext i
  apply Subtype.ext
  rw [nashProfile_val, nashQuantity, eq_div_iff (mul_pos hb hn1).ne']
  have hi := hq i
  rcases le_total (a - c - b * ∑ j, (q j).val) 0 with h | h
  · rw [max_eq_left h] at hsum
    linarith
  · rw [max_eq_right h] at hsum hi
    linear_combination ((n : ℝ) + 1) * hi - hsum

/-- Every symmetric Nash profile equals the candidate: a special case of `cournotNash_unique`. -/
theorem cournotNash_unique_symmetric (n : ℕ) (a b c : ℝ) (hn : 0 < n) (hb : 0 < b) (hca : c < a)
    (q : Fin n → { q : ℝ // 0 ≤ q }) (_hsymm : ∀ i j : Fin n, (q i).val = (q j).val)
    (hNash : (cournotGame n a b c hn).IsNash q) (i : Fin n) :
    (q i).val = nashQuantity n a b c := by
  rw [cournotNash_unique n a b c hn hb hca q hNash, nashProfile_val]

end Leancollusion
