/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.CartelAgreement
public import Leancollusion.PartialCartel

/-!
# Theorem 29: when a cartel with outsiders lasts

In the repeated game, the members of the cartel in Theorem 28 share its output equally, the
outsiders respond as they did there, and any departure leads to the Nash equilibrium forever. This
is subgame perfect iff the members gain at all and are patient enough.

This is only one of the agreements that the members could make. `Leancollusion.CartelScreenCap`
covers the others.

## Definitions

* `cartelShare`: a member's part of `cartelQuantity`.
* `cartelDiscount`: how patient the members must be.

## Theorems

* `cartelShare_mul`: `cartelShare` relative to the Nash quantity.
* `agreement_isCartelEquilibrium`: this is an equilibrium in the sense of Theorem 28.
* `cartel_isSubgamePerfect_iff`: when grim trigger sustains it.
* `cartelDiscount_lt_one`: patient enough members exist whenever they gain.
* `cartelDiscount_zero`: with no outsiders, the threshold is that of Theorem 4.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n o : ℕ} {a b k δ : ℝ} {C : Finset (Fin n)}

/-- Each of `m` members' part of `cartelQuantity`. -/
noncomputable def cartelShare (m o : ℕ) (a b k : ℝ) (hb : 0 < b) (hk : k ≤ a) : {q : ℝ // 0 ≤ q} :=
  ⟨cartelQuantity o a b k / m, div_nonneg (symmetricQuantity_nonneg _ a b k hb hk) m.cast_nonneg⟩

/-- How patient the `m` members must be when there are `o` outsiders. -/
noncomputable def cartelDiscount (m o : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (m + o + 1) ^ 2 /
    (((m : ℝ) - 1) * (m + o + 1) ^ 2 + 4 * m * (m - ((o : ℝ) + 1) ^ 2))

/-- A member's share, relative to the Nash quantity. -/
theorem cartelShare_mul {m : ℕ} (hb : 0 < b) (hk : k ≤ a) (hm : 0 < m) (ho : m + o = n) :
    (cartelShare m o a b k hb hk).val * (m * ((o : ℝ) + 2)) =
      symmetricQuantity n a b k * (m + o + 1) := by
  have hn : (n : ℝ) = m + o := by exact_mod_cast ho.symm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : (o : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + o + 1 ≠ 0 := by positivity
  change cartelQuantity o a b k / m * _ = _
  unfold cartelQuantity symmetricQuantity
  push_cast
  rw [hn]
  field_simp
  ring

/-- Sharing `cartelQuantity` equally gives one of the equilibria in Theorem 28. -/
theorem agreement_isCartelEquilibrium (hb : 0 < b) (hk : k ≤ a) (hC : C.Nonempty)
    (ho : C.card + o = n) :
    IsCartelEquilibrium n a b k C
      (agreementProfile C o a b k (cartelShare C.card o a b k hb hk)) := by
  have hm : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have htotal : C.card * (cartelShare C.card o a b k hb hk).val = cartelQuantity o a b k :=
    mul_div_cancel₀ _ hm
  refine (cartelEquilibrium_iff hb hk hC ho _).2 ⟨?_, fun i hi => ?_⟩
  · rw [Finset.sum_congr rfl fun i hi => congrArg Subtype.val (agreement_member _ hi),
      Finset.sum_const, nsmul_eq_mul, htotal]
  · have hs := cartelQuantity_mul (a := a) (k := k) o hb
    rw [agreement_outsider _ hi]
    change max 0 ((a - k - b * (C.card * (cartelShare C.card o a b k hb hk).val)) / _) = _
    rw [htotal, show a - k - b * cartelQuantity o a b k =
      cartelQuantity o a b k * (b * ((o : ℝ) + 1)) by linarith,
      mul_div_cancel_right₀ _ (by positivity)]
    exact max_eq_right (symmetricQuantity_nonneg _ a b k hb hk)

/-- **Theorem 29:** with at least two members, grim trigger sustains the cartel in a subgame-perfect
equilibrium iff there are more than `(o + 1) ^ 2` members, with `o` outsiders, and
`cartelDiscount ≤ δ`. -/
theorem cartel_isSubgamePerfect_iff (hb : 0 < b) (hk : k < a) (hC : 2 ≤ C.card)
    (ho : C.card + o = n) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (agreementProfile C o a b k (cartelShare C.card o a b k hb hk.le))
          (symmetricProfile n a b k hb hk.le)) ↔
      (o + 1) ^ 2 < C.card ∧ cartelDiscount C.card o ≤ δ := by
  have hC0 : 0 < C.card := by omega
  have hn : (n : ℝ) = C.card + o := by exact_mod_cast ho.symm
  have hm : (0 : ℝ) < C.card - 1 := sub_pos.2 (by exact_mod_cast hC)
  have hm0 : (0 : ℝ) < C.card := by linarith
  have ho0 : (0 : ℝ) ≤ o := o.cast_nonneg
  have hN : 0 < symmetricQuantity n a b k := div_pos (sub_pos.2 hk) (by positivity)
  have hshare := cartelShare_mul (a := a) (k := k) hb hk.le hC0 ho
  have hgap : (symmetricQuantity n a b k - (cartelShare C.card o a b k hb hk.le).val) *
      (C.card * ((o : ℝ) + 2)) =
        symmetricQuantity n a b k * ((C.card - 1) * ((o : ℝ) + 1)) := by linarith
  have hlt : (cartelShare C.card o a b k hb hk.le).val < symmetricQuantity n a b k :=
    sub_pos.1 (pos_of_mul_pos_left (hgap ▸ mul_pos hN (mul_pos hm (by linarith))) (by positivity))
  have hden : 0 < ((C.card : ℝ) - 1) * (C.card + o + 1) ^ 2 := by positivity
  have hslack : (4 * δ * ((o : ℝ) + 1) * (C.card - o - 1) * symmetricQuantity n a b k -
        (symmetricQuantity n a b k - (cartelShare C.card o a b k hb hk.le).val) *
          ((1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1))) *
          (C.card * ((o : ℝ) + 2)) =
      symmetricQuantity n a b k * ((o : ℝ) + 1) *
        (δ * (4 * C.card * (C.card - ((o : ℝ) + 1) ^ 2)) -
          (1 - δ) * (((C.card : ℝ) - 1) * (C.card + o + 1) ^ 2)) := by
    rw [hn]
    linear_combination -((1 - δ) * ((C.card : ℝ) + o + 1) ^ 2 +
      4 * δ * C.card * ((o : ℝ) + 1)) * hgap
  have hiff : (symmetricQuantity n a b k - (cartelShare C.card o a b k hb hk.le).val) *
        ((1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * C.card * ((o : ℝ) + 1)) ≤
      4 * δ * ((o : ℝ) + 1) * (C.card - o - 1) * symmetricQuantity n a b k ↔
      (1 - δ) * (((C.card : ℝ) - 1) * (C.card + o + 1) ^ 2) ≤
        δ * (4 * C.card * (C.card - ((o : ℝ) + 1) ^ 2)) := by
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show 0 < (C.card : ℝ) * (o + 2) by positivity),
      hslack, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
  rw [agreement_isSubgamePerfect_iff hb hk (Finset.card_pos.1 hC0) ho hδ0 hδ1 hlt, hiff,
    cartelDiscount,
    show (o + 1) ^ 2 < C.card ↔ ((o : ℝ) + 1) ^ 2 < C.card by exact_mod_cast Iff.rfl]
  constructor
  · intro h
    have hpos : 0 < 4 * C.card * ((C.card : ℝ) - ((o : ℝ) + 1) ^ 2) :=
      pos_of_mul_pos_right ((mul_pos (sub_pos.2 hδ1) hden).trans_le h) hδ0
    refine ⟨sub_pos.1 (pos_of_mul_pos_right hpos (by positivity)), ?_⟩
    rw [div_le_iff₀ (add_pos hden hpos)]
    linarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ (add_pos hden (mul_pos (by positivity) (sub_pos.2 h1)))] at h2
    linarith

/-- If the members gain, some discount factor below 1 is enough. -/
theorem cartelDiscount_lt_one {m : ℕ} (hm : 2 ≤ m) (h : (o + 1) ^ 2 < m) :
    cartelDiscount m o < 1 := by
  have hm' : (0 : ℝ) < m - 1 := sub_pos.2 (by exact_mod_cast hm)
  have h' : 0 < 4 * m * ((m : ℝ) - ((o : ℝ) + 1) ^ 2) :=
    mul_pos (by linarith) (sub_pos.2 (by exact_mod_cast h))
  have hnum : 0 < ((m : ℝ) - 1) * (m + o + 1) ^ 2 := by positivity
  rw [cartelDiscount, div_lt_one (add_pos hnum h')]
  linarith

/-- With no outsiders this is the threshold for full collusion under grim trigger. -/
theorem cartelDiscount_zero {m : ℕ} (hm : 2 ≤ m) : cartelDiscount m 0 = criticalDiscount m := by
  have hm' : (m : ℝ) - 1 ≠ 0 := (sub_pos.2 (by exact_mod_cast hm)).ne'
  rw [cartelDiscount, criticalDiscount, ← mul_div_mul_left (((m : ℝ) + 1) ^ 2) _ hm']
  congr 1 <;> push_cast <;> ring

end Leancollusion
