/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.CredibleThreats
import Mathlib.Tactic

/-!
# Theorem 19 for two firms

Two firms can share the monopoly output in a subgame-perfect equilibrium from `3 / 19` up, about
`0.158`. Here they are shown not to below `5 / 32`, about `0.156`. So the threshold is known to
within about one percent.

The argument is the one for three firms, but it counts something that is left out there. Neither
firm's value is ever below its worst one, so both the cheater and its punisher keep at least that
much, and it has to come out of the total. The firm to look at is the one whose worst value is
lower.

## Theorems

* `two_firms_history`: two inequalities that must hold after some history.
* `two_firms_arithmetic`: they have no solution below `5 / 32`.
* `two_firms_bound`: two firms need `5 / 32 ≤ δ`.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {a b k δ : ℝ}

/-- Let `V` be the worst value of firm `i`, in units of `(a - k) ^ 2 / b`, and suppose that the
other firm's is no lower. For any `c` above `V`, after some history the outputs `l` of firm `i` and
`z` of the other firm leave firm `i` less than `c` to gain, and pay both firms enough. -/
theorem two_firms_history (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 2 a b k) δ σ) {i j : Fin 2} (hij : j ≠ i) {V c : ℝ}
    (hV : ((a - k) ^ 2 / b * V : ℝ) = ⨅ h, value (game 2 a b k) δ σ h i)
    (hVj : (((a - k) ^ 2 / b * V : ℝ) : EReal) ≤ ⨅ h, value (game 2 a b k) δ σ h j) (hc : V < c) :
    ∃ l z : ℝ, 0 ≤ l ∧ 0 ≤ z ∧ (∀ y, 0 ≤ y → y * (1 - z - y) < c) ∧ ∀ y, 0 ≤ y →
      (1 - δ) * (y * (1 - l - y)) + (1 + δ) * V ≤
        (1 - δ) * ((l + z) * (1 - (l + z))) + δ * (1 / 4) := by
  have hm : 0 < a - k := sub_pos.mpr hk
  have hm' := hm.ne'
  have hu : 0 < (a - k) ^ 2 / b := by positivity
  obtain ⟨h, -, hh⟩ := exists_harsh_history (c := c) hb hk hδ0 hδ1 hσ i
    (by rw [← hV]; exact EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_left hc hu))
  have hsum : ∀ f : Fin 2 → ℝ, ∑ m, f m = f i + f j := by
    intro f
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact add_comm _ _
    · exact absurd rfl hij
  have hQ : totalOutput σ h = (σ i h).val + (σ j h).val := hsum _
  refine ⟨(σ i h).val * b / (a - k), (totalOutput σ h - (σ i h).val) * b / (a - k),
    div_nonneg (mul_nonneg (σ i h).property hb.le) hm.le, ?_, hh, fun y hy => ?_⟩
  · rw [hQ, add_sub_cancel_left]
    exact div_nonneg (mul_nonneg (σ j h).property hb.le) hm.le
  choose w hw using fun m => exists_real_value hb hδ0 hδ1 hσ h m
  have htotal := total_value_le hb hk hδ0 hδ1 h
    (x := (σ i h).val * b / (a - k) + (totalOutput σ h - (σ i h).val) * b / (a - k)) (by ring) hw
  rw [hsum] at htotal
  have hwi : (a - k) ^ 2 / b * V ≤ w i :=
    EReal.coe_le_coe_iff.mp (by rw [← hw i, hV]; exact iInf_le _ h)
  have hwj := oneShot_le_value _ hδ0 hσ (fun g => hVj.trans (iInf_le _ g)) h
    (scaled a b k hb hk.le y hy)
  rw [hw j] at hwj
  have hwj := EReal.coe_le_coe_iff.mp hwj
  have hpay : (game 2 a b k).payoff j (Function.update (fun m => σ m h) j
      (scaled a b k hb hk.le y hy)) =
        (a - k) ^ 2 / b * (y * (1 - (σ i h).val * b / (a - k) - y)) := by
    rw [game_payoff_update, profit_update]
    change y * ((a - k) / b) * (a - b * (totalOutput σ h - (σ j h).val + y * ((a - k) / b)) - k) = _
    rw [hQ, add_sub_cancel_right]
    field_simp
    ring
  rw [hpay] at hwj
  refine le_of_mul_le_mul_left ?_ hu
  linarith

/-- Those inequalities have no solution when `δ < 5 / 32`. -/
theorem two_firms_arithmetic {V : ℝ} (hδ : 1 / 9 ≤ δ) (hδ' : δ < 5 / 32) (hV : V < 13 / 320)
    (h : ∀ c, V < c → ∃ l z : ℝ, 0 ≤ l ∧ 0 ≤ z ∧ (∀ y, 0 ≤ y → y * (1 - z - y) < c) ∧ ∀ y, 0 ≤ y →
      (1 - δ) * (y * (1 - l - y)) + (1 + δ) * V ≤
        (1 - δ) * ((l + z) * (1 - (l + z))) + δ * (1 / 4)) : False := by
  have hδ1 : 0 < 1 - δ := by linarith
  -- Bound the rival's output, and then its profit, by expressions that are linear in `c`.
  have hlinear : ∀ c, V < c → 0 ≤ c → (1 - δ) * (1 / 5 * (2194 / 1000 *
      (1 - (4 * c / (403 / 1000) + 403 / 1000) / 2) - (597 / 1000) ^ 2 - 1)) + (1 + δ) * V ≤
        δ * (1 / 4) := by
    intro c hc hc0
    obtain ⟨l, z, hl, hz, h1, h2⟩ := h c hc
    have hz1 : 1 - z ≤ (4 * c / (403 / 1000) + 403 / 1000) / 2 := by
      rcases le_total z 1 with hz1 | hz1
      · have := h1 ((1 - z) / 2) (by linarith)
        linarith [sq_nonneg (1 - z - 403 / 1000)]
      · linarith
    have hprofit : (1 - δ) * (1 / 5 * (z ^ 2 + z - 1)) + (1 + δ) * V ≤ δ * (1 / 4) := by
      rcases le_total l 1 with hl1 | hl1
      · have := h2 ((1 - l) / 2) (by linarith)
        linarith [mul_nonneg hδ1.le (sq_nonneg (l - (3 / 5 - 4 / 5 * z)))]
      · have := h2 0 le_rfl
        have hgap : 1 / 5 * (z ^ 2 + z - 1) ≤ (l + z) * (l + z - 1) := by
          nlinarith [mul_nonneg hl hz, mul_nonneg (sub_nonneg.mpr hl1) hl]
        linarith [mul_le_mul_of_nonneg_left hgap hδ1.le]
    have htangent : 2194 / 1000 * (1 - (4 * c / (403 / 1000) + 403 / 1000) / 2) -
        (597 / 1000) ^ 2 - 1 ≤ z ^ 2 + z - 1 := by
      linarith [sq_nonneg (z - 597 / 1000)]
    linarith [mul_le_mul_of_nonneg_left htangent hδ1.le]
  -- What is left holds for every `c` above `V`, so also at `V` itself.
  have hV0 : 0 ≤ V := by
    by_contra hneg
    obtain ⟨_, _, _, _, h1, _⟩ := h (V / 2) (by linarith)
    have := h1 0 le_rfl
    linarith
  have hlimit : (1 - δ) * (1 / 5 * (2194 / 1000 *
      (1 - (4 * V / (403 / 1000) + 403 / 1000) / 2) - (597 / 1000) ^ 2 - 1)) + (1 + δ) * V ≤
        δ * (1 / 4) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hlinear (V + ε / 3) (by linarith) (by linarith)
    linarith [mul_pos hδ1 hε, mul_pos (by linarith : 0 < δ) hε]
  have hcoef : 0 < 4388 / 2015 * (1 - δ) - (1 + δ) := by linarith
  linarith [mul_pos (sub_pos.mpr hV) hcoef]

/-- **Theorem 19, two firms:** two firms need `5 / 32 ≤ δ` to share the monopoly output in a
subgame-perfect equilibrium. -/
theorem two_firms_bound (hb : 0 < b) (hk : k < a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {σ : ∀ i : Fin 2, RepeatedStrategy (fun _ => {q : ℝ // 0 ≤ q}) i}
    (hσ : IsSubgamePerfect (game 2 a b k) δ σ)
    (hplay : ∀ t, play σ [] t = collusiveProfile 2 a b k hb hk.le) : 5 / 32 ≤ δ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hlim := leastDiscount_le_of_isRepeatedNash hb hk two_pos hδ0 hδ1 hσ.isRepeatedNash hplay
  norm_num [leastDiscount] at hlim
  have hu : 0 < (a - k) ^ 2 / b := div_pos (pow_pos (sub_pos.mpr hk) 2) hb
  have hreal : ∀ i, ∃ V : ℝ, (((a - k) ^ 2 / b * V : ℝ) : EReal) =
      ⨅ h, value (game 2 a b k) δ σ h i := by
    intro i
    obtain ⟨w, hw⟩ := exists_real_value hb hδ0 hδ1 hσ [] i
    have hv := EReal.coe_toReal (ne_top_of_le_ne_top (hw ▸ EReal.coe_ne_top w) (iInf_le _ []))
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (le_iInf fun h => value_nonneg hδ0 hδ1 hσ h i))
    refine ⟨(⨅ h, value (game 2 a b k) δ σ h i).toReal / ((a - k) ^ 2 / b), ?_⟩
    rw [mul_div_cancel₀ _ hu.ne']
    exact hv
  choose V hV using hreal
  have hfinish : ∀ i j : Fin 2, j ≠ i → V i ≤ V j → False := by
    intro i j hij hle
    have hsmall : V i < 13 / 320 := by
      have h := threat_bound (c := 13 / 320) hb hk (by linarith) hδ1 hσ hplay i
        (by push_cast; linarith)
      rw [← hV i] at h
      exact lt_of_mul_lt_mul_left (EReal.coe_lt_coe_iff.mp h) hu.le
    refine two_firms_arithmetic hlim hlt hsmall fun c hc =>
      two_firms_history hb hk hδ0 hδ1 hσ hij (hV i) ?_ hc
    rw [← hV j]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hle hu.le)
  rcases le_total (V 0) (V 1) with h | h
  · exact hfinish 0 1 (by decide) h
  · exact hfinish 1 0 (by decide) h

end Leancollusion
