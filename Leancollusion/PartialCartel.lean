/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

import Mathlib.Tactic
public import Leancollusion.JointDeviations
public import Leancollusion.RepeatedCollusion

/-!
# Theorem 28: a cartel that some firms do not join

Some firms form a cartel and choose their quantities together, to earn the most in total. The others
each look after themselves. This is about a single period, and takes for granted that the members
keep to the cartel. `Leancollusion.PartialCartelStable` asks when they do.

The cartel acts like one firm. So the market looks like a smaller one, and the screen reads less
than 1. The members only gain if there are more of them than `(o + 1) ^ 2`, where `o` is the number
of outsiders. This is the merger paradox of Salant, Switzer and Reynolds, for a cartel in place of a
merger. Their result that a merger needs four fifths of the market follows. Their analysis of
mergers that save costs is not covered.

## Definitions

* `cartelProblem`: the cartel moves together, and each outsider moves alone.
* `IsCartelEquilibrium`: neither the cartel nor any outsider can gain.
* `cartelQuantity`: what the cartel produces in total, and what each outsider produces.
* `cartelScreen`: what the markup screen reads.

## Theorems

* `cartelQuantity_mul`: `cartelQuantity` in terms of the market's size.
* `sum_eq_cartel`: total output, from the cartel's output and a common output for the outsiders.
* `cartelEquilibrium_iff`: the cartel and each outsider produce `cartelQuantity`.
* `cartelEquilibrium_total`: total output is that of a market with the cartel as one firm.
* `cartelEquilibrium_screen`: the markup screen reads `cartelScreen`.
* `cartelScreen_lt`: with any outsiders, it reads less than `2 / (o + 2)`.
* `cartel_gains_iff`: the members gain iff there are more than `(o + 1) ^ 2` of them.
* `four_fifths_of_gains`: so they are at least four fifths of the firms.

## References

* Stephen W. Salant, Sheldon Switzer and Robert J. Reynolds (1983), *Losses from Horizontal Merger:
  The Effects of an Exogenous Change in Industry Structure on Cournot-Nash Equilibrium*, Quarterly
  Journal of Economics 98(2), 185–199. [DOI: 10.2307/1885620](https://doi.org/10.2307/1885620).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot MathEconLib.GameTheory

variable {n o : ℕ} {a b k : ℝ} {C : Finset (Fin n)}

/-- The members of `C` choose their quantities together and care about their total profit. Each
outsider chooses alone and cares about its own. A deviator is a set of firms: `C` or one
outsider. -/
def cartelProblem (n : ℕ) (a b k : ℝ) (C : Finset (Fin n)) :
    EquilibriumProblem (Finset (Fin n)) (Fin n → {q : ℝ // 0 ≤ q}) ℝ where
  deviation D q r := (D = C ∨ ∃ i ∉ C, D = {i}) ∧ ∀ i ∉ D, r i = q i
  value D q := ∑ i ∈ D, (game n a b k).payoff i q
  valid _ := True

/-- Neither the cartel nor any outsider can gain by changing its quantities. -/
def IsCartelEquilibrium (n : ℕ) (a b k : ℝ) (C : Finset (Fin n))
    (q : Fin n → {q : ℝ // 0 ≤ q}) : Prop :=
  (cartelProblem n a b k C).IsEquilibrium q

/-- With `o` outsiders, the cartel's total output and each outsider's output. It is one firm's share
in a market of `o + 1` firms. -/
noncomputable def cartelQuantity (o : ℕ) (a b k : ℝ) : ℝ := symmetricQuantity (o + 1) a b k

/-- `cartelQuantity` in terms of the market's size. -/
theorem cartelQuantity_mul (o : ℕ) (hb : 0 < b) :
    b * cartelQuantity o a b k * ((o : ℝ) + 2) = a - k := by
  have : (o : ℝ) + 1 + 1 ≠ 0 := by positivity
  unfold cartelQuantity symmetricQuantity
  push_cast
  field_simp
  ring

/-- Total output when each outsider produces `s`. -/
theorem sum_eq_cartel (ho : C.card + o = n) {q : Fin n → {q : ℝ // 0 ≤ q}} {s : ℝ}
    (hs : ∀ i ∉ C, (q i).val = s) : ∑ i, (q i).val = ∑ i ∈ C, (q i).val + o * s := by
  have hcard : Cᶜ.card = o := by rw [Finset.card_compl, Fintype.card_fin]; omega
  rw [← Finset.sum_add_sum_compl C, Finset.sum_congr rfl fun i hi => hs i (Finset.mem_compl.1 hi),
    Finset.sum_const, hcard, nsmul_eq_mul]

/-- In equilibrium, the cartel produces `cartelQuantity` in total and each outsider produces it
alone. The members may split their total in any way. -/
theorem cartelEquilibrium_iff (hb : 0 < b) (hk : k ≤ a) (hC : C.Nonempty) (ho : C.card + o = n)
    (q : Fin n → {q : ℝ // 0 ≤ q}) :
    IsCartelEquilibrium n a b k C q ↔
      ∑ i ∈ C, (q i).val = cartelQuantity o a b k ∧
        ∀ i ∉ C, (q i).val = cartelQuantity o a b k := by
  have hs := cartelQuantity_mul (a := a) (k := k) o hb
  have hs0 : 0 ≤ cartelQuantity o a b k := symmetricQuantity_nonneg (o + 1) a b k hb hk
  have hfoc : IsCartelEquilibrium n a b k C q ↔
      b * ∑ i ∈ C, (q i).val = max 0 (a - k - b * ∑ i, (q i).val) ∧
        ∀ i ∉ C, b * (q i).val = max 0 (a - k - b * ∑ i, (q i).val) := by
    rw [IsCartelEquilibrium, EquilibriumProblem.isEquilibrium_iff, ← no_joint_gain_iff hb hC]
    constructor
    · refine fun h => ⟨fun r hr => h.2 C r ⟨Or.inl rfl, hr⟩, fun i hi => ?_⟩
      have := (no_joint_gain_iff hb (Finset.singleton_nonempty i) q).1
        fun r hr => h.2 {i} r ⟨Or.inr ⟨i, hi, rfl⟩, hr⟩
      rwa [Finset.sum_singleton] at this
    · rintro ⟨h1, h2⟩
      refine ⟨trivial, ?_⟩
      rintro D r ⟨rfl | ⟨i, hi, rfl⟩, hr⟩
      · exact h1 r hr
      · refine (no_joint_gain_iff hb (Finset.singleton_nonempty i) q).2 ?_ r hr
        rw [Finset.sum_singleton]
        exact h2 i hi
  rw [hfoc]
  constructor
  · rintro ⟨h1, h2⟩
    have heq : ∀ i ∉ C, (q i).val = ∑ i ∈ C, (q i).val := fun i hi =>
      mul_left_cancel₀ hb.ne' ((h2 i hi).trans h1.symm)
    have hx : ∑ i ∈ C, (q i).val = cartelQuantity o a b k := by
      have ho2 : (0 : ℝ) < o + 2 := by positivity
      rw [sum_eq_cartel ho heq] at h1
      set x := ∑ i ∈ C, (q i).val
      have hx0 : 0 ≤ x := Finset.sum_nonneg fun i _ => (q i).property
      rcases le_total (a - k - b * (x + o * x)) 0 with hd | hd
      · rw [max_eq_left hd] at h1
        have hx : x = 0 := (mul_eq_zero.1 h1).resolve_left hb.ne'
        rw [hx] at hd ⊢
        have : b * cartelQuantity o a b k * ((o : ℝ) + 2) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_right ho2.ne'
        exact ((mul_eq_zero.1 this).resolve_left hb.ne').symm
      · rw [max_eq_right hd] at h1
        exact mul_left_cancel₀ (mul_pos hb ho2).ne' (by linarith)
    exact ⟨hx, fun i hi => (heq i hi).trans hx⟩
  · rintro ⟨h1, h2⟩
    have hmargin : a - k - b * ∑ i, (q i).val = b * cartelQuantity o a b k := by
      rw [sum_eq_cartel ho h2, h1]
      linarith
    rw [hmargin, max_eq_right (mul_nonneg hb.le hs0), h1]
    exact ⟨rfl, fun i hi => by rw [h2 i hi]⟩

/-- Total output is the Nash one for a market where the cartel is a single firm. -/
theorem cartelEquilibrium_total (hb : 0 < b) (hk : k ≤ a) (hC : C.Nonempty) (ho : C.card + o = n)
    {q : Fin n → {q : ℝ // 0 ≤ q}} (hq : IsCartelEquilibrium n a b k C q) :
    ∑ i, (q i).val = nashTotalQuantity (o + 1) a b k := by
  obtain ⟨h1, h2⟩ := (cartelEquilibrium_iff hb hk hC ho q).1 hq
  rw [sum_eq_cartel ho h2, h1]
  unfold nashTotalQuantity cartelQuantity
  push_cast
  ring

/-- What the markup screen reads when `m` firms form a cartel and `o` do not. -/
noncomputable def cartelScreen (m o : ℕ) : ℝ :=
  2 * ((m : ℝ) - 1) / (((m : ℝ) + o - 1) * ((o : ℝ) + 2))

/-- **Theorem 28:** the markup screen reads `cartelScreen` at the price in a cartel equilibrium. -/
theorem cartelEquilibrium_screen (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n) (hC : C.Nonempty)
    (ho : C.card + o = n) {q : Fin n → {q : ℝ // 0 ≤ q}} (hq : IsCartelEquilibrium n a b k C q) :
    markupScreen (a - b * ∑ i, (q i).val) (a - b * nashTotalQuantity n a b k)
      (a - b * monopolyQuantity a b k) = cartelScreen C.card o := by
  have hn' : (n : ℝ) = C.card + o := by exact_mod_cast ho.symm
  have h2 : (2 : ℝ) ≤ C.card + o := by rw [← hn']; exact_mod_cast hn
  have h1 : (C.card : ℝ) + o - 1 ≠ 0 := by linarith
  have h3 : (C.card : ℝ) + o + 1 ≠ 0 := by linarith
  have h4 : (o : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h5 : (o : ℝ) + 2 ≠ 0 := by positivity
  have hak : a - k ≠ 0 := by linarith
  rw [markupScreen, price_gap_eq n hb, cartelEquilibrium_total hb hk.le hC ho hq, hn', cartelScreen,
    div_eq_div_iff (by positivity) (mul_ne_zero h1 h5)]
  unfold nashTotalQuantity symmetricQuantity
  push_cast
  rw [hn']
  field_simp
  ring

/-- If any firm stays out, the screen reads less than `2 / (o + 2)`, however large the cartel. -/
theorem cartelScreen_lt {m : ℕ} (hm : 0 < m) (ho : 0 < o) :
    cartelScreen m o < 2 / ((o : ℝ) + 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ho' : (1 : ℝ) ≤ o := by exact_mod_cast ho
  rw [cartelScreen, div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_pos (show (0 : ℝ) < o by linarith) (show (0 : ℝ) < o + 2 by linarith)]

/-- The members of a cartel with at least two firms earn more than at the Nash equilibrium iff there
are more than `(o + 1) ^ 2` of them. (Salant, Switzer and Reynolds 1983.) -/
theorem cartel_gains_iff (hb : 0 < b) (hk : k < a) (hC : 2 ≤ C.card) (ho : C.card + o = n)
    {q : Fin n → {q : ℝ // 0 ≤ q}} (hq : IsCartelEquilibrium n a b k C q) :
    C.card * nashProfit n a b k < ∑ i ∈ C, (game n a b k).payoff i q ↔ (o + 1) ^ 2 < C.card := by
  have hn' : (n : ℝ) = C.card + o := by exact_mod_cast ho.symm
  have hC' : (2 : ℝ) ≤ C.card := by exact_mod_cast hC
  have hC0 : C.Nonempty := Finset.card_pos.1 (by omega)
  have hak : 0 < (a - k) ^ 2 := pow_pos (sub_pos.mpr hk) 2
  have h1 : (0 : ℝ) < C.card + o + 1 := by positivity
  have h2 : (0 : ℝ) < o + 2 := by positivity
  have hgain : ∑ i ∈ C, (game n a b k).payoff i q - C.card * nashProfit n a b k =
      (a - k) ^ 2 * ((C.card : ℝ) - 1) / (b * (o + 2) ^ 2 * (C.card + o + 1) ^ 2) *
        (C.card - (o + 1) ^ 2) := by
    have h3 : (o : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [sum_payoff, cartelEquilibrium_total hb hk.le hC0 ho hq,
      ((cartelEquilibrium_iff hb hk.le hC0 ho q).1 hq).1]
    unfold cartelQuantity nashTotalQuantity symmetricQuantity nashProfit
    push_cast
    rw [hn', show (o : ℝ) + 1 + 1 = o + 2 by ring]
    field_simp
    ring
  rw [← sub_pos, hgain, mul_pos_iff_of_pos_left
    (div_pos (mul_pos hak (by linarith)) (by positivity)), sub_pos]
  exact_mod_cast Iff.rfl

/-- So a cartel that gains has at least four fifths of the firms. -/
theorem four_fifths_of_gains {m : ℕ} (h : (o + 1) ^ 2 < m) : 4 * (m + o) ≤ 5 * m := by
  nlinarith [sq_nonneg ((o : ℤ) - 1)]

end Leancollusion
