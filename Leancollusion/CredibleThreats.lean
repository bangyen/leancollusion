/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.TargetedCartels
public import Leancollusion.TotalOutput
import Mathlib.Tactic

/-!
# Theorem 19: credible threats need more patience

Theorem 17 says that two or three firms could share the monopoly output from the limit of Theorem 6
up, if they could threaten what they would not carry out. Here that is shown to matter. With
credible threats two firms need `1 / 8 ≤ δ`, and not just `1 / 9`, and three firms need
`251 / 1000 ≤ δ`, and not just `1 / 4`.

Close to the limit, the threat must leave a cheater with almost nothing. Then its rivals must nearly
flood the market, and each of them would rather cut back, since collusion cannot repay the loss.

These bounds are not exact. For two firms the threshold is between `1 / 8` and the `9 / 56` of
Theorem 9, and for three firms between `251 / 1000` and `4 / 15`. `Leancollusion.LimitAttained` has
four firms, which need a longer argument.

## Theorems

* `exists_harsh_history`: a history where a firm's rivals leave it with little to gain.
* `punishers_bound`: what the rivals would gain by cutting back is limited by total value.
* `threat_bound`: a cheater's worst value is small if `δ` is.
* `two_firms_bound`: two firms need `1 / 8 ≤ δ`.
* `three_firms_bound`: three firms need `251 / 1000 ≤ δ`.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- If firm `i`'s worst value is below `(a - k) ^ 2 / b * c`, then after some history its value is
too, and its rivals produce so much that no quantity earns it that. Here `z` is the
rivals' output in units of `(a - k) / b`. -/
theorem exists_harsh_history (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) (i : Fin n) {c : ℝ}
    (hc : (⨅ h, value (game n a b k) δ σ h i) < ((a - k) ^ 2 / b * c : ℝ)) :
    ∃ h, value (game n a b k) δ σ h i < ((a - k) ^ 2 / b * c : ℝ) ∧ ∀ y : ℝ, 0 ≤ y →
      y * (1 - (totalOutput σ h - (σ i h).val) * b / (a - k) - y) < c := by
  have hm : 0 < a - k := sub_pos.mpr hk
  have hu : 0 < (a - k) ^ 2 / b := by positivity
  obtain ⟨w, hw⟩ := exists_real_value hb hδ0 hδ1 hσ [] i
  obtain ⟨v, hv⟩ : ∃ v : ℝ, (v : EReal) = ⨅ h, value (game n a b k) δ σ h i :=
    ⟨_, EReal.coe_toReal (ne_top_of_le_ne_top (hw ▸ EReal.coe_ne_top w) (iInf_le _ []))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
        (le_iInf fun h => value_nonneg hδ0 hδ1 hσ h i))⟩
  rw [← hv] at hc
  have hc := EReal.coe_lt_coe_iff.mp hc
  have hlt : (⨅ h, value (game n a b k) δ σ h i) <
      ((1 - δ) * ((a - k) ^ 2 / b * c) + δ * v : ℝ) := by
    rw [← hv]
    exact EReal.coe_lt_coe_iff.mpr
      (by linarith [mul_lt_mul_of_pos_left hc (sub_pos.mpr hδ1)])
  obtain ⟨h, hh⟩ := iInf_lt_iff.mp hlt
  refine ⟨h, hh.trans_le (EReal.coe_le_coe_iff.mpr ?_), fun y hy => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hc.le hδ0]
  have hle := (oneShot_le_value _ hδ0 hσ (fun h => hv ▸ iInf_le _ h) h
    (scaled a b k hb hk.le y hy)).trans_lt hh
  have hle := EReal.coe_lt_coe_iff.mp hle
  have hpay : (game n a b k).payoff i (Function.update (fun j => σ j h) i
      (scaled a b k hb hk.le y hy)) = (a - k) ^ 2 / b *
        (y * (1 - (totalOutput σ h - (σ i h).val) * b / (a - k) - y)) := by
    have hm' := hm.ne'
    rw [game_payoff_update, profit_update]
    change y * ((a - k) / b) * (a - b * (totalOutput σ h - (σ i h).val + y * ((a - k) / b)) - k) = _
    field_simp
    ring
  rw [hpay] at hle
  exact lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_left (lt_of_add_lt_add_right hle) (sub_pos.mpr hδ1).le) hu.le

/-- After any history, let `l` be firm `i`'s output and `z` its rivals' output, in units of
`(a - k) / b`. What the rivals would earn if each switched to `y` in turn is limited by any bound
on total value. -/
theorem punishers_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ) (i : Fin n)
    (h : History fun _ : Fin n => {q : ℝ // 0 ≤ q}) {l z y B : ℝ} (hy : 0 ≤ y)
    (hB : ∀ w : Fin n → ℝ, (∀ j, value (game n a b k) δ σ h j = w j) →
      ∑ j, w j ≤ (a - k) ^ 2 / b * B)
    (hl : l = (σ i h).val * b / (a - k))
    (hz : z = (totalOutput σ h - (σ i h).val) * b / (a - k)) :
    (1 - δ) * (y * ((n - 1) * (1 - l) - (n - 2) * z - (n - 1) * y)) ≤ B := by
  have hm : 0 < a - k := sub_pos.mpr hk
  have hm' := hm.ne'
  have hu : 0 < (a - k) ^ 2 / b := by positivity
  choose w hw using fun j => exists_real_value hb hδ0 hδ1 hσ h j
  have hsum := hB w hw
  have hw0 : ∀ j, 0 ≤ w j := fun j =>
    EReal.coe_le_coe_iff.mp (hw j ▸ value_nonneg hδ0 hδ1 hσ h j)
  set s := scaled a b k hb hk.le y hy with hs
  have hdev : ∀ j, (1 - δ) * (game n a b k).payoff j (Function.update (fun j => σ j h) j s) ≤
      w j := by
    intro j
    have hle := oneShot_le_value _ hδ0 hσ (fun h => value_nonneg hδ0 hδ1 hσ h j) h s
    rw [hw j, mul_zero, add_zero] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (1 - δ) * (game n a b k).payoff j (Function.update (fun j => σ j h) j s) ≤ ∑ j, w j :=
    (Finset.sum_le_sum fun j _ => hdev j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hw0 j)
  -- Add up the rivals' profits from the switch.
  have hall := sum_deviation_payoff (a := a) (b := b) (k := k) i.pos (fun j => σ j h) s
  have hone : (game n a b k).payoff i (Function.update (fun j => σ j h) i s) =
      s.val * (a - b * (totalOutput σ h - (σ i h).val + s.val) - k) := by
    rw [game_payoff_update, profit_update]
    rfl
  rw [← Finset.mul_sum] at hrest
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hone] at hall
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hQ : totalOutput σ h = (l + z) * ((a - k) / b) := by
    rw [hl, hz]
    field_simp
    ring
  have hq : (σ i h).val = l * ((a - k) / b) := by
    rw [hl]
    field_simp
  have hs' : s.val = y * ((a - k) / b) := rfl
  have hrivals : ∑ j ∈ Finset.univ.erase i,
      (game n a b k).payoff j (Function.update (fun j => σ j h) j s) =
        (a - k) ^ 2 / b * (y * ((n - 1) * (1 - l) - (n - 2) * z - (n - 1) * y)) := by
    rw [eq_sub_of_add_eq' hall]
    change n * (s.val * (a - k - ((n : ℝ) - 1) * b * (totalOutput σ h / n) - b * s.val)) - _ = _
    rw [hQ, hq, hs']
    field_simp
    ring
  rw [hrivals] at hrest
  refine le_of_mul_le_mul_left ?_ hu
  linarith

/-- If collusion is sustained, a cheater's worst value is at most what makes cheating break even. -/
theorem threat_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin n, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game n a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile n a b k hb hk.le) (i : Fin n) {c : ℝ}
    (hc : 1 / (4 * n) < (1 - δ) * ((n + 1) ^ 2 / (16 * n ^ 2)) + δ * c) :
    (⨅ h, value (game n a b k) δ σ h i) < ((a - k) ^ 2 / b * c : ℝ) := by
  by_contra hle
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hu : 0 < (a - k) ^ 2 / b := div_pos (pow_pos (sub_pos.mpr hk) 2) hb
  have hdev := oneShot_le_value _ hδ0.le hσ (fun h => (not_lt.mp hle).trans (iInf_le _ h)) []
    ⟨deviationQuantity n a b k, deviationQuantity_nonneg n hb hk.le⟩
  have hstart : (fun j => σ j []) = collusiveProfile n a b k hb hk.le := hplay 0
  rw [hstart, deviationProfit_eq, value_of_constant hδ0.le hδ1 hplay, collusiveProfit_eq] at hdev
  have hdev := EReal.coe_le_coe_iff.mp hdev
  have hD : deviationProfit n a b k = (a - k) ^ 2 / b * ((n + 1) ^ 2 / (16 * n ^ 2)) := by
    unfold deviationProfit
    field_simp
  have hC : collusiveProfit n a b k = (a - k) ^ 2 / b * (1 / (4 * n)) := by
    unfold collusiveProfit
    field_simp
  rw [hD, hC] at hdev
  linarith [mul_lt_mul_of_pos_left hc hu]

/-- **Theorem 19, two firms:** sharing the monopoly output in a subgame-perfect equilibrium needs
`1 / 8 ≤ δ`. -/
theorem two_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 2 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 2 a b k hb hk.le) : 1 / 8 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk two_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  obtain ⟨h, -, hh⟩ := exists_harsh_history (c := 1 / 64) hb hk hδ0 hδ1 hσ 0
    (threat_bound hb hk (by linarith) hδ1 hσ hplay 0 (by push_cast; linarith))
  obtain ⟨l, hl⟩ : ∃ l, l = (σ 0 h).val * b / (a - k) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (totalOutput σ h - (σ 0 h).val) * b / (a - k) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ div_nonneg (mul_nonneg (σ 0 h).property hb.le) (sub_pos.mpr hk).le
  rw [← hz] at hh
  -- The rival produces more than three quarters of what floods the market.
  have hz34 : 3 / 4 < z := by
    by_contra hz'
    have := hh ((1 - z) / 2) (by linarith)
    nlinarith
  have hx : l + z = totalOutput σ h * b / (a - k) := by
    rw [hl, hz]
    ring
  have hbound := fun y hy => punishers_bound (y := y) hb hk hδ0 hδ1 hσ 0 h hy
    (fun _ hw => total_value_le hb hk hδ0 hδ1 h hx hw) hl hz
  push_cast at hbound
  rcases le_total l 1 with hl1 | hl1
  · have := hbound ((1 - l) / 2) (by linarith)
    have hgap : 1 / 16 ≤ (1 - l) ^ 2 / 4 - (l + z) * (1 - (l + z)) := by
      nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hz34.le), sq_nonneg l]
    linarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδ1.le)]
  · have := hbound 0 le_rfl
    have hgap : 1 / 16 ≤ -((l + z) * (1 - (l + z))) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδ1.le)]

/-- **Theorem 19, three firms:** sharing the monopoly output in a subgame-perfect equilibrium needs
`251 / 1000 ≤ δ`. -/
theorem three_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 3, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 3 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 3 a b k hb hk.le) : 251 / 1000 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk three_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  obtain ⟨h, -, hh⟩ := exists_harsh_history (c := 1 / 1600) hb hk hδ0 hδ1 hσ 0
    (threat_bound hb hk (by linarith) hδ1 hσ hplay 0 (by push_cast; linarith))
  obtain ⟨l, hl⟩ : ∃ l, l = (σ 0 h).val * b / (a - k) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (totalOutput σ h - (σ 0 h).val) * b / (a - k) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ div_nonneg (mul_nonneg (σ 0 h).property hb.le) (sub_pos.mpr hk).le
  rw [← hz] at hh
  have hz95 : 19 / 20 < z := by
    by_contra hz'
    have := hh ((1 - z) / 2) (by linarith)
    nlinarith
  have hx : l + z = totalOutput σ h * b / (a - k) := by
    rw [hl, hz]
    ring
  have hbound := fun y hy => punishers_bound (y := y) hb hk hδ0 hδ1 hσ 0 h hy
    (fun _ hw => total_value_le hb hk hδ0 hδ1 h hx hw) hl hz
  push_cast at hbound
  rcases le_total (l + z / 2) 1 with hl1 | hl1
  · have := hbound ((1 - l - z / 2) / 2) (by linarith)
    have hgap : 9 / 100 ≤ (1 - l - z / 2) ^ 2 / 2 - (l + z) * (1 - (l + z)) := by
      nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hz95.le), sq_nonneg l,
        sq_nonneg (z - 19 / 20)]
    linarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδ1.le)]
  · have := hbound 0 le_rfl
    have hgap : 9 / 100 ≤ -((l + z) * (1 - (l + z))) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hδ1.le)]

end Leancollusion
