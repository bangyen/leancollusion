/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.TotalOutput
import Mathlib.Tactic

/-!
# Theorem 12: the cap holds in every period, for any pure strategies

Theorem 11 caps the markup screen when all firms always produce the same quantity. Here firms may
produce different quantities, and change them over time in any way. Below the limit of Theorem 6 the
same cap holds after every history of every subgame-perfect equilibrium.

Two steps replace symmetry. Suppose every firm considers the same deviation. Adding up what each
would earn leaves only total output, so splitting the market unequally does not help. And the most
that firms can hope to earn from tomorrow on is bounded by the lowest output that they ever choose,
so varying it over time does not help either.

At or above that limit the cap is at least 1, and the monopoly output is within reach of at least
five firms by Theorem 10, so there is no useful cap.

## Theorems

* `leastQuantityAny_le_nash`: the least quantity is at most the Nash quantity.
* `collusive_lt_leastQuantityAny`: below the limit it is above the collusive quantity.
* `leastQuantityAny_le_totalOutput`: total output is never below `n` times the least quantity.
* `screen_le_screenCap_every`: the screen never reads above the cap.
* `screen_lt_one_every`: so below the limit it never reaches the monopoly reading.

## References

* Dilip Abreu (1986), *Extremal Equilibria of Oligopolistic Supergames*, Journal of Economic Theory
  39(1), 191–225. [DOI: 10.1016/0022-0531(86)90025-6](https://doi.org/10.1016/0022-0531(86)90025-6).
-/

@[expose] public section

namespace Leancollusion

open Filter MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- The least quantity is at most the Nash quantity. -/
theorem leastQuantityAny_le_nash (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1) :
    leastQuantityAny n a b k δ ≤ symmetricQuantity n a b k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [leastQuantityAny, symmetricQuantity, div_le_div_iff₀
    (mul_pos hb (capDenominator_pos hn hδ1)) (mul_pos hb (by linarith))]
  linarith [mul_nonneg (mul_nonneg (sub_pos.mpr hk).le hb.le) (Real.sqrt_nonneg δ)]

/-- Below the limit of Theorem 6, the least quantity is above the collusive one. -/
theorem collusive_lt_leastQuantityAny (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ1 : δ < 1)
    (hδ : δ < leastDiscount n) : collusiveQuantity n a b k < leastQuantityAny n a b k δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : √δ < ((n : ℝ) - 1) / ((n : ℝ) + 1) :=
    (Real.sqrt_lt' (div_pos (by linarith) (by linarith))).mpr hδ
  rw [lt_div_iff₀ (by linarith)] at hr
  rw [collusiveQuantity, monopolyQuantity, leastQuantityAny, div_div, div_lt_div_iff₀
    (by positivity) (mul_pos hb (capDenominator_pos hn hδ1))]
  linarith [mul_lt_mul_of_pos_left hr (mul_pos (sub_pos.mpr hk) hb)]

/-- Below the limit of Theorem 6, total output is never below `n` times the least quantity. -/
theorem leastQuantityAny_le_totalOutput (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hδ : δ < leastDiscount n)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) :
    leastQuantityAny n a b k δ ≤ totalOutput σ h / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hbdd : BddBelow (Set.range (totalOutput σ)) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact Finset.sum_nonneg fun j _ => (σ j g).property⟩
  -- `m` is the lowest total output, or the monopoly output if that is higher.
  set M := monopolyQuantity a b k with hM
  set m := max (⨅ g, totalOutput σ g) M with hm
  have hMeq : 2 * b * M = a - k := by
    rw [hM, monopolyQuantity]
    field_simp
  have hMm : M ≤ m := le_max_right _ _
  have hB : ∀ g, totalOutput σ g * (a - b * totalOutput σ g - k) ≤ m * (a - b * m - k) := by
    intro g
    rcases le_total (⨅ g, totalOutput σ g) M with hle | hle
    · rw [hm, max_eq_right hle]
      exact monopoly_optimal hb _
    · have hmg : m ≤ totalOutput σ g := by
        rw [hm, max_eq_left hle]
        exact ciInf_le hbdd g
      have hprod := mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr hmg)
        (by linarith : 0 ≤ totalOutput σ g + m - 2 * M))
      linear_combination hprod + (m - totalOutput σ g) * hMeq
  have hkey : leastQuantityAny n a b k δ ≤ m / n := by
    by_contra hlt
    have hlt := not_le.mp hlt
    have hnash : m / n < symmetricQuantity n a b k :=
      hlt.trans_le (leastQuantityAny_le_nash hb hk hn hδ1)
    refine absurd (leastQuantityAny_le_of_bound hb hk hn hδ0 hδ1 hnash ?_) (not_le.mpr hlt)
    have hcont : Continuous fun x : ℝ => n * ((1 - δ) * (b * bestReply n a b k (x / n) ^ 2)) := by
      unfold bestReply
      fun_prop
    have hreply : Continuous fun x : ℝ => bestReply n a b k (x / n) := by
      unfold bestReply
      fun_prop
    have hev : ∀ᶠ x in nhdsWithin m (Set.Ioi m),
        n * ((1 - δ) * (b * bestReply n a b k (x / n) ^ 2)) ≤ m * (a - b * m - k) := by
      have hpos := (hreply.tendsto m).eventually (lt_mem_nhds (bestReply_pos hb hk hn hnash))
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxm
      obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt ((le_max_left _ M).trans_lt (hm ▸ hxm))
      have hmono : bestReply n a b k (x / n) ≤ bestReply n a b k (totalOutput σ g / n) := by
        unfold bestReply
        have h1 := div_le_div_of_nonneg_right hg.le hn0.le
        have h2 : (0 : ℝ) ≤ ((n : ℝ) - 1) * b :=
          mul_nonneg (by linarith) hb.le
        exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left h1 h2])
          (by linarith)
      refine le_trans ?_ (deviation_le_of_bound hb (by omega) hδ0 hδ1 hσ hB g
        (hx.le.trans hmono))
      have hsq := pow_le_pow_left₀ hx.le hmono 2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq hb.le) (sub_nonneg.mpr hδ1.le)) hn0.le
    have hle := le_of_tendsto (hcont.tendsto m |>.mono_left nhdsWithin_le_nhds) hev
    refine le_of_mul_le_mul_left (hle.trans (le_of_eq ?_)) hn0
    field_simp
  -- Below the limit the monopoly output is out of reach, so `m` is the lowest total output.
  have hcoll := (collusive_lt_leastQuantityAny hb hk hn hδ1 hδ).trans_le hkey
  rw [collusiveQuantity, div_lt_div_iff_of_pos_right hn0] at hcoll
  have hmin : m = ⨅ g, totalOutput σ g := by
    rcases max_choice (⨅ g, totalOutput σ g) M with h' | h'
    · exact h'
    · exact absurd (hm.trans h') hcoll.ne'
  exact hkey.trans (div_le_div_of_nonneg_right (hmin ▸ ciInf_le hbdd h) hn0.le)

/-- **Theorem 12:** below the limit of Theorem 6, the markup screen never reads above `screenCap`,
after any history of any subgame-perfect equilibrium in pure strategies. -/
theorem screen_le_screenCap_every (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hδ : δ < leastDiscount n)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) :
    markupScreen (a - b * totalOutput σ h) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) ≤ screenCap n δ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub := screenCap_sub hb hk hn hδ1 (totalOutput σ h / n)
  rw [mul_div_cancel₀ _ (by linarith : (n : ℝ) ≠ 0)] at hsub
  rw [← sub_nonneg, hsub]
  exact mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith)))
    (sub_nonneg.mpr (leastQuantityAny_le_totalOutput hb hk hn hδ0 hδ1 hδ hσ h))

/-- Below the limit of Theorem 6, the screen never reaches the monopoly reading, in any
subgame-perfect equilibrium in pure strategies. -/
theorem screen_lt_one_every (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hδ : δ < leastDiscount n)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) :
    markupScreen (a - b * totalOutput σ h) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) < 1 :=
  (screen_le_screenCap_every hb hk hn hδ0 hδ1 hδ hσ h).trans_lt
    (not_le.mp fun hle => not_le.mpr hδ ((one_le_screenCap_iff hn hδ1).1 hle))

end Leancollusion
