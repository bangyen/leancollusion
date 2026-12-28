/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Leancollusion.OneShot
import Leancollusion.TotalOutput
import Mathlib.Tactic
public import Leancollusion.PunishmentPath

/-!
# Theorem 27: punishments can treat the punishers alike

Suppose that some subgame-perfect equilibrium shares the monopoly output. Its punishments may be
different for each firm, and may have the punishers produce different quantities. This file shows
that nothing is gained by that: there are punishment paths, the same for every cheater and with all
punishers alike, that do as well up to any `ε`.

There are two steps. The firm to look at is the one whose worst value is lowest, since its
punishment is harsh enough for every other firm. And the punishers' outputs and values can be
replaced by their averages. What they would each earn by switching to the same quantity depends on
their rivals' output only through a sum, so it averages too.

So a discount factor at which no such paths exist cannot sustain the monopoly output. The numerical
lower limits in the README rest on this. `path_isSubgamePerfect` is a converse, but only for a path
that starts exactly at the worst value, so the two problems are not proved to have the same
threshold.

Using one worst punishment for each player is the idea of Abreu (1988). Averaging the punishers is
specific to this model, where profit is linear in rivals' output.

## Theorems

* `exists_punishmentPath`: the paths that a subgame-perfect equilibrium gives.

## References

* Dilip Abreu (1988), *On the Theory of Infinitely Repeated Games with Discounting*, Econometrica
  56(2), 383–396. [DOI: 10.2307/1911077](https://doi.org/10.2307/1911077).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- **Theorem 27:** if a subgame-perfect equilibrium shares the monopoly output, there is a worst
value `v` that deters cheating, and for every `ε` a punishment path that starts within `ε` of it,
the same for every cheater and with all punishers alike. -/
theorem exists_punishmentPath (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) :
    ∃ v : ℝ, 0 ≤ v ∧ (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * v ≤ 1 / (4 * n) ∧
      ∀ ε, 0 < ε → ∃ P : PunishmentPath n δ v, v ≤ P.A 0 ∧ P.A 0 < v + ε ∧
        ∀ t, P.A t + (n - 1) * P.B t ≤ 1 / 4 := by
  have hm : 0 < a - k := sub_pos.mpr hk
  have hm' := hm.ne'
  have hu : 0 < (a - k) ^ 2 / b := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set u := (a - k) ^ 2 / b with hudef
  -- Values and outputs in the units of the path.
  have hreal : ∀ g j, ∃ w : ℝ, value (game n a b k) δ σ g j = (u * w : ℝ) := by
    intro g j
    obtain ⟨w, hw⟩ := exists_real_value hb hδ0 hδ1 hσ g j
    exact ⟨w / u, by rw [hw, mul_div_cancel₀ _ hu.ne']⟩
  choose w hw using hreal
  have hworst : ∀ j, ∃ V : ℝ, ((u * V : ℝ) : EReal) = ⨅ g, value (game n a b k) δ σ g j := by
    intro j
    have hv := EReal.coe_toReal
      (ne_top_of_le_ne_top (hw [] j ▸ EReal.coe_ne_top _) (iInf_le _ []))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (le_iInf fun g => value_nonneg hδ0 hδ1 hσ g j))
    exact ⟨(⨅ g, value (game n a b k) δ σ g j).toReal / u, by
      rw [mul_div_cancel₀ _ hu.ne']
      exact hv⟩
  choose V hV using hworst
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min V
  have hlow : ∀ g j, ((u * V i : ℝ) : EReal) ≤ value (game n a b k) δ σ g j := fun g j =>
    (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hi j) hu.le)).trans
      ((hV j).le.trans (iInf_le _ g))
  have hdev : ∀ g j (y : ℝ), 0 ≤ y → (1 - δ) *
      (y * (1 - (totalOutput σ g - (σ j g).val) * b / (a - k) - y)) + δ * V i ≤ w g j := by
    intro g j y hy
    have h := oneShot_le_value _ hδ0 hσ (fun g => hlow g j) g (scaled a b k hb hk.le y hy)
    rw [hw g j] at h
    have h := EReal.coe_le_coe_iff.mp h
    have hpay : (game n a b k).payoff j (Function.update (fun m => σ m g) j
        (scaled a b k hb hk.le y hy)) =
          u * (y * (1 - (totalOutput σ g - (σ j g).val) * b / (a - k) - y)) := by
      rw [game_payoff_update, profit_update]
      change y * ((a - k) / b) *
        (a - b * (totalOutput σ g - (σ j g).val + y * ((a - k) / b)) - k) = _
      rw [hudef]
      field_simp
      ring
    rw [hpay] at h
    refine le_of_mul_le_mul_left ?_ hu
    linarith
  have hrec : ∀ g j, w g j = (1 - δ) * ((σ j g).val * b / (a - k) *
      (1 - totalOutput σ g * b / (a - k))) + δ * w ((fun m => σ m g) :: g) j := by
    intro g j
    have h := value_succ _ hδ0 σ g j (hw ((fun m => σ m g) :: g) j)
    rw [hw g j] at h
    have h := EReal.coe_eq_coe_iff.mp h
    have hpay : (game n a b k).payoff j (fun m => σ m g) =
        u * ((σ j g).val * b / (a - k) * (1 - totalOutput σ g * b / (a - k))) := by
      change (σ j g).val * (a - b * totalOutput σ g - k) = _
      rw [hudef]
      field_simp
      ring
    rw [hpay] at h
    refine mul_left_cancel₀ hu.ne' ?_
    linear_combination h
  refine ⟨V i, ?_, ?_, fun ε hε => ?_⟩
  · have h : ((0 : ℝ) : EReal) ≤ (u * V i : ℝ) :=
      (hV i).symm ▸ le_iInf fun g => value_nonneg hδ0 hδ1 hσ g i
    exact nonneg_of_mul_nonneg_right (EReal.coe_le_coe_iff.mp h) hu
  · have h := oneShot_le_value _ hδ0 hσ (fun g => hlow g i) []
      ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩
    have hstart : (fun j => σ j []) = collusiveProfile n a b k hb hk.le := hplay 0
    rw [hstart, deviationProfit_eq, value_eq_of_play_eq hδ0 hδ1 hplay, collusiveProfit_eq] at h
    have h := EReal.coe_le_coe_iff.mp h
    have hD : deviationProfit n a b k = u * ((n + 1) ^ 2 / (16 * n ^ 2)) := by
      rw [deviationProfit, hudef]
      field_simp
    have hC : collusiveProfit n a b k = u * (1 / (4 * n)) := by
      rw [collusiveProfit, hudef]
      field_simp
    rw [hD, hC] at h
    refine le_of_mul_le_mul_left ?_ hu
    linarith
  · -- Start where firm `i` is nearly as badly off as it can be, and follow the equilibrium.
    obtain ⟨g₀, hg₀⟩ := iInf_lt_iff.mp ((hV i).symm.le.trans_lt
      (EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_left (lt_add_of_pos_right (V i) hε) hu)))
    set g : ℕ → History fun _ : Fin n => {q : ℝ // 0 ≤ q} := fun t => historyAfter σ g₀ t
    have hcard : ∀ c : ℝ, ∑ _j ∈ Finset.univ.erase i, c = ((n : ℝ) - 1) * c := by
      intro c
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub i.pos, Nat.cast_one]
    have hrivals : ∀ t, ∑ j ∈ Finset.univ.erase i, (σ j (g t)).val =
        totalOutput σ (g t) - (σ i (g t)).val := by
      intro t
      rw [totalOutput, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have htotal : ∀ t, w (g t) i +
        (n - 1) * ((∑ j ∈ Finset.univ.erase i, w (g t) j) / (n - 1)) ≤ 1 / 4 := by
      intro t
      have h := total_value_le hb hk hδ0 hδ1 (g t) rfl (hw (g t))
      rw [← Finset.mul_sum] at h
      have h := le_of_mul_le_mul_left h hu
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
      rw [mul_div_cancel₀ _ hn1.ne']
      have hsq := mul_nonneg (sub_nonneg.mpr hδ1.le)
        (sq_nonneg (totalOutput σ (g t) * b / (a - k) - 1 / 2))
      linarith
    have hw0 : ∀ g j, 0 ≤ w g j := fun g j => nonneg_of_mul_nonneg_right
      (EReal.coe_le_coe_iff.mp (hw g j ▸ value_nonneg hδ0 hδ1 hσ g j)) hu
    refine ⟨{
      l := fun t => (σ i (g t)).val * b / (a - k)
      h := fun t => (totalOutput σ (g t) - (σ i (g t)).val) * b / (a - k) / (n - 1)
      A := fun t => w (g t) i
      B := fun t => (∑ j ∈ Finset.univ.erase i, w (g t) j) / (n - 1)
      l_nonneg := fun t => div_nonneg (mul_nonneg (σ i (g t)).property hb.le) hm.le
      h_nonneg := fun t => by
        rw [← hrivals]
        exact div_nonneg (div_nonneg (mul_nonneg
          (Finset.sum_nonneg fun j _ => (σ j (g t)).property) hb.le) hm.le) hn1.le
      A_eq := fun t => ?_
      B_eq := fun t => ?_
      A_dev := fun t y hy => ?_
      B_dev := fun t y hy => ?_
      bounded := ⟨1 / 4, fun t => ?_⟩ }, ?_, ?_, htotal⟩
    · refine (hrec (g t) i).trans ?_
      congr 2
      field_simp
      ring
    · have hsum : ∑ j ∈ Finset.univ.erase i, w (g t) j = (1 - δ) *
          ((totalOutput σ (g t) - (σ i (g t)).val) * b / (a - k) *
            (1 - totalOutput σ (g t) * b / (a - k))) +
              δ * ∑ j ∈ Finset.univ.erase i, w (g (t + 1)) j := by
        rw [Finset.sum_congr rfl fun j _ => hrec (g t) j, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, hrivals]
        rfl
      rw [hsum]
      field_simp
      ring
    · refine le_trans (le_of_eq ?_) (hdev (g t) i y hy)
      field_simp
    · rw [le_div_iff₀ hn1]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hdev (g t) j y hy)
      have hterm : ∀ j, (1 - δ) * (y * (1 - (totalOutput σ (g t) - (σ j (g t)).val) * b / (a - k) -
          y)) + δ * V i = ((1 - δ) * (y * (1 - totalOutput σ (g t) * b / (a - k) - y)) + δ * V i) +
            (1 - δ) * y * b / (a - k) * (σ j (g t)).val := by
        intro j
        ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, hcard, ← Finset.mul_sum,
        hrivals]
      field_simp
      ring
    · have h0 := hw0 (g t) i
      have h1 : 0 ≤ (∑ j ∈ Finset.univ.erase i, w (g t) j) / ((n : ℝ) - 1) :=
        div_nonneg (Finset.sum_nonneg fun j _ => hw0 (g t) j) hn1.le
      have h2 := htotal t
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ n - 2) h1
      have h4 := mul_nonneg hn1.le h1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have h := hlow g₀ i
      rw [hw] at h
      exact le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp h) hu
    · rw [hw] at hg₀
      exact lt_of_mul_lt_mul_left (EReal.coe_lt_coe_iff.mp hg₀) hu.le

end Leancollusion
