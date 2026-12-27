/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.CartelAgreement
import Mathlib.Tactic

/-!
# Theorem 30: the screen when some firms stay out

The members may agree on any common quantity below the Nash one, and the outsiders respond to it.
Grim trigger sustains the agreement iff the markup screen reads at most `maxCartelScreen`.

In Theorem 28 the cartel takes the outsiders' quantities as given. Here the outsiders respond to
what the members agreed on, so a smaller output can pay. That is why more than `o + 1` members are
enough to gain something, and not `(o + 1) ^ 2`. With fewer, grim trigger sustains nothing below the
Nash quantity.

The punishment is always Nash reversion, the members all produce the same quantity, and the
outsiders respond within the same period.

## Definitions

* `maxCartelScreen`: the highest screen reading that grim trigger sustains.

## Theorems

* `agreement_screen`: what the screen reads, from the members' quantity.
* `agreement_isSubgamePerfect_iff_screen`: when grim trigger sustains the agreement.
* `maxCartelScreen_lt`: a bound on the reading for any discount factor.
* `agreement_gains`: every such agreement gives all firms more than the Nash profit.
* `exists_agreement_iff`: some agreement is sustainable iff there are more than `o + 1` members.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n o : ℕ} {a b k δ : ℝ} {C : Finset (Fin n)}

/-- The highest markup-screen reading that grim trigger sustains with `m` members and `o`
outsiders. -/
noncomputable def maxCartelScreen (m o : ℕ) (δ : ℝ) : ℝ :=
  8 * δ * m * ((m : ℝ) - o - 1) /
    (((m : ℝ) + o - 1) * ((1 - δ) * ((m : ℝ) + o + 1) ^ 2 + 4 * δ * m * ((o : ℝ) + 1)))

/-- What the screen reads when the members agree on `x`. -/
theorem agreement_screen (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (ho : C.card + o = n)
    {x : {q : ℝ // 0 ≤ q}} (hx : x.val ≤ symmetricQuantity n a b k) :
    markupScreen (a - b * ∑ i, (agreementProfile C o a b k x i).val)
        (a - b * nashTotalQuantity n a b k) (a - b * monopolyQuantity a b k) =
      2 * C.card / (((o : ℝ) + 1) * ((n : ℝ) - 1) * symmetricQuantity n a b k) *
        (symmetricQuantity n a b k - x.val) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := (sub_pos.2 (by exact_mod_cast hn)).ne'
  have hak : a - k ≠ 0 := (sub_pos.2 hk).ne'
  have hN : a - k = symmetricQuantity n a b k * (b * ((n : ℝ) + 1)) := by
    unfold symmetricQuantity
    field_simp
  have hN0 : symmetricQuantity n a b k ≠ 0 := fun h => hak (by rw [hN, h, zero_mul])
  have hprice : a - b * ∑ i, (agreementProfile C o a b k x i).val -
      (a - b * nashTotalQuantity n a b k) =
        b * (C.card * (symmetricQuantity n a b k - x.val) / ((o : ℝ) + 1)) := by
    rw [← outsiderReply_eq hb hk.le ho hx, mul_div_cancel_left₀ _ (by positivity)]
    unfold nashTotalQuantity
    linear_combination agreement_total hb hk.le ho hx - hN
  rw [markupScreen, hprice, price_gap_eq n hb, hN]
  field_simp

/-- **Theorem 30:** grim trigger sustains an agreement below the Nash quantity iff the markup
screen, at the price it gives, reads at most `maxCartelScreen`. -/
theorem agreement_isSubgamePerfect_iff_screen (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hC : C.Nonempty) (ho : C.card + o = n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x : {q : ℝ // 0 ≤ q}}
    (hx : x.val < symmetricQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (agreementProfile C o a b k x) (symmetricProfile n a b k hb hk.le)) ↔
      markupScreen (a - b * ∑ i, (agreementProfile C o a b k x i).val)
        (a - b * nashTotalQuantity n a b k) (a - b * monopolyQuantity a b k) ≤
          maxCartelScreen C.card o δ := by
  have hn' : (n : ℝ) = C.card + o := by exact_mod_cast ho.symm
  have hn1 : (0 : ℝ) < (C.card : ℝ) + o - 1 := by
    rw [← hn']
    exact sub_pos.2 (by exact_mod_cast hn)
  have hm : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hN : 0 < symmetricQuantity n a b k := div_pos (sub_pos.2 hk) (by positivity)
  have hD : 0 < (1 - δ) * ((C.card : ℝ) + o + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hδ1) (by positivity)) (by positivity)
  rw [agreement_isSubgamePerfect_iff hb hk hC ho hδ0 hδ1 hx, agreement_screen hb hk hn ho hx.le,
    hn', ← sub_nonneg, ← sub_nonneg (b := _ / _ * _)]
  have hfactor : maxCartelScreen C.card o δ -
      2 * C.card / (((o : ℝ) + 1) * ((C.card : ℝ) + o - 1) * symmetricQuantity n a b k) *
        (symmetricQuantity n a b k - x.val) =
      2 * C.card / (((o : ℝ) + 1) * ((C.card : ℝ) + o - 1) * symmetricQuantity n a b k *
          ((1 - δ) * ((C.card : ℝ) + o + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1))) *
        (4 * δ * ((o : ℝ) + 1) * (C.card - o - 1) * symmetricQuantity n a b k -
          (symmetricQuantity n a b k - x.val) *
            ((1 - δ) * ((C.card : ℝ) + o + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1))) := by
    have h1 := hn1.ne'
    have h2 := hD.ne'
    unfold maxCartelScreen
    field_simp
    ring
  rw [hfactor, mul_nonneg_iff_of_pos_left (by positivity)]

/-- However patient the members are, the screen reads less than this. -/
theorem maxCartelScreen_lt {m : ℕ} (hm : o + 1 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    maxCartelScreen m o δ < 2 * ((m : ℝ) - o - 1) / (((m : ℝ) + o - 1) * ((o : ℝ) + 1)) := by
  have hm' : (o : ℝ) + 1 < m := by exact_mod_cast hm
  have ho0 : (0 : ℝ) ≤ o := o.cast_nonneg
  have h1 : 0 < (m : ℝ) - o - 1 := by linarith
  have h2 : 0 < (m : ℝ) + o - 1 := by linarith
  have h3 : 0 < (1 - δ) * ((m : ℝ) + o + 1) ^ 2 := mul_pos (sub_pos.2 hδ1) (by positivity)
  have h4 : 0 ≤ 4 * δ * m * ((o : ℝ) + 1) := by positivity
  rw [maxCartelScreen, div_lt_div_iff₀ (mul_pos h2 (by linarith)) (by positivity)]
  linarith [mul_pos (mul_pos h1 h2) h3]

/-- If grim trigger sustains an agreement below the Nash quantity, every firm earns more than the
Nash profit. -/
theorem agreement_gains (hb : 0 < b) (hk : k < a) (hC : C.Nonempty) (ho : C.card + o = n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : {q : ℝ // 0 ≤ q}} (hx : x.val < symmetricQuantity n a b k)
    (h : IsSubgamePerfect (game n a b k) δ
      (grimTrigger (agreementProfile C o a b k x) (symmetricProfile n a b k hb hk.le)))
    (i : Fin n) : nashProfit n a b k < (game n a b k).payoff i (agreementProfile C o a b k x) := by
  rw [agreement_isSubgamePerfect_iff hb hk hC ho hδ0.le hδ1 hx] at h
  have hnash : nashProfit n a b k = b * symmetricQuantity n a b k ^ 2 := by
    unfold nashProfit symmetricQuantity
    field_simp
  have hr := outsiderReply_eq (a := a) (k := k) hb hk.le ho hx.le
  have hlt := lt_outsiderReply (a := a) (k := k) hb hk.le hC.card_pos ho hx
  have hm : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hN0 := symmetricQuantity_nonneg n a b k hb hk.le
  have hcut : C.card * (symmetricQuantity n a b k - x.val) <
      (C.card - o - 1) * symmetricQuantity n a b k := by
    have hpos := mul_pos (sub_pos.2 hx) (mul_pos (sub_pos.2 hδ1) (sq_pos_of_pos
      (show (0 : ℝ) < n + 1 by positivity)))
    exact lt_of_mul_lt_mul_left (a := 4 * δ * ((o : ℝ) + 1)) (by linarith) (by positivity)
  rw [agreement_payoff hb hk.le ho hx.le, hnash]
  by_cases hi : i ∈ C
  · rw [agreement_member x hi]
    have hprod := mul_pos (sub_pos.2 hlt) (show 0 < C.card * symmetricQuantity n a b k -
      ((o : ℝ) + 1) * (outsiderReply C.card o a b k x).val by linarith)
    have hgain : 0 < C.card * (x.val * (outsiderReply C.card o a b k x).val -
        symmetricQuantity n a b k ^ 2) := by
      linear_combination hprod - (outsiderReply C.card o a b k x).val * hr
    linarith [mul_pos hb (pos_of_mul_pos_right hgain hm.le)]
  · rw [agreement_outsider x hi]
    linarith [mul_pos hb (sub_pos.2 (pow_lt_pow_left₀ hlt hN0 two_ne_zero))]

/-- Members with any patience can sustain some agreement below the Nash quantity iff there are more
than `o + 1` of them, with `o` outsiders. -/
theorem exists_agreement_iff (hb : 0 < b) (hk : k < a) (hC : C.Nonempty) (ho : C.card + o = n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∃ x : {q : ℝ // 0 ≤ q}, x.val < symmetricQuantity n a b k ∧
      IsSubgamePerfect (game n a b k) δ
        (grimTrigger (agreementProfile C o a b k x) (symmetricProfile n a b k hb hk.le))) ↔
      o + 1 < C.card := by
  have hN : 0 < symmetricQuantity n a b k := div_pos (sub_pos.2 hk) (by positivity)
  have hm : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hpos : 0 < (1 - δ) * ((n : ℝ) + 1) ^ 2 := mul_pos (sub_pos.2 hδ1) (by positivity)
  have hD : 0 < (1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1) := by positivity
  have hcast : o + 1 < C.card ↔ 0 < (C.card : ℝ) - o - 1 := by
    rw [sub_sub, sub_pos]
    exact_mod_cast Iff.rfl
  rw [hcast]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [agreement_isSubgamePerfect_iff hb hk hC ho hδ0.le hδ1 hx] at h
    have h := pos_of_mul_pos_left ((mul_pos (sub_pos.2 hx) hD).trans_le h) hN.le
    exact pos_of_mul_pos_right h (by positivity)
  · intro h
    -- The largest cut in output that the condition allows.
    set e := 4 * δ * ((o : ℝ) + 1) * (C.card - o - 1) * symmetricQuantity n a b k /
      ((1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1))
    have he : 0 < e := by positivity
    have heN : e ≤ symmetricQuantity n a b k := by
      rw [div_le_iff₀ hD]
      have ho0 : (0 : ℝ) ≤ (o : ℝ) + 1 := by positivity
      linarith [mul_pos hN hpos, mul_nonneg (mul_nonneg (mul_nonneg hδ0.le ho0) ho0) hN.le]
    refine ⟨⟨symmetricQuantity n a b k - e, sub_nonneg.2 heN⟩, sub_lt_self _ he, ?_⟩
    rw [agreement_isSubgamePerfect_iff hb hk hC ho hδ0.le hδ1 (sub_lt_self _ he), sub_sub_cancel]
    exact (div_mul_cancel₀ _ hD.ne').le

end Leancollusion
