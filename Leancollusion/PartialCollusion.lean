/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.CartelScreenCap
public import Leancollusion.Payoffs
public import Leancollusion.SubgamePerfect
import Mathlib.Tactic

/-!
# Theorem 5: how much collusion impatient firms can sustain

Theorem 4 says when firms can share the monopoly output. Here they may agree on any common quantity
`q` below the Nash quantity, again under grim trigger. The agreement is subgame perfect exactly when
`q` is at least `leastQuantity`, which has a closed form. Some collusion is always sustainable when
`0 < δ`, however impatient the firms are.

In terms of the markup screen, the agreement is sustainable exactly when the screen reads at most
`8 * n * δ / ((n + 1) ^ 2 - δ * (n - 1) ^ 2)`. This bound reaches 1, the monopoly reading, exactly
at the critical discount factor of Theorem 4.

This is the case of `Leancollusion.CartelScreenCap` where no firm stays out.

The punishment is always Nash reversion. A harsher one may sustain more:
`Leancollusion.ScreenCap` has the bound for any punishment.

From Friedman (1971) this takes the trigger strategies. The bound is worked out here for the linear
Cournot game.

## Definitions

* `leastQuantity`: the lowest quantity that grim trigger sustains.
* `maxScreen`: the highest screen reading that grim trigger sustains.

## Theorems

* `agreementProfile_univ`: with no outsiders, an agreement is a common quantity.
* `screenDenominator_pos`: the denominator in both closed forms is positive.
* `uniform_isSubgamePerfect_iff`: subgame perfection as a lower bound on the quantity.
* `exists_profitable_collusion`: for any `0 < δ`, firms can beat the Nash profit.
* `maxCartelScreen_zero`: with no outsiders, the bound on the screen is `maxScreen`.
* `uniform_isSubgamePerfect_iff_screen`: subgame perfection as an upper bound on the screen.
* `one_le_maxScreen_iff`: the bound reaches the monopoly reading at the critical discount factor.

## References

* James W. Friedman (1971), *A Non-cooperative Equilibrium for Supergames*, Review of Economic
  Studies 38(1), 1–12. [DOI: 10.2307/2296617](https://doi.org/10.2307/2296617).
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n : ℕ} {a b k δ : ℝ}

/-- The lowest common quantity that grim trigger sustains. -/
noncomputable def leastQuantity (n : ℕ) (a b k δ : ℝ) : ℝ :=
  (a - k) * (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) * ((n : ℝ) + 3)) /
    (b * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2))

/-- The highest markup-screen reading that grim trigger sustains. -/
noncomputable def maxScreen (n : ℕ) (δ : ℝ) : ℝ :=
  8 * n * δ / (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2)

/-- With no outsiders, an agreement is a common quantity. -/
theorem agreementProfile_univ (q : {q : ℝ // 0 ≤ q}) :
    agreementProfile (Finset.univ : Finset (Fin n)) 0 a b k q = uniformProfile n q :=
  funext fun i => agreement_member q (Finset.mem_univ i)

/-- The denominator shared by `leastQuantity` and `maxScreen` is positive. -/
theorem screenDenominator_pos (hn : 2 ≤ n) (hδ1 : δ < 1) :
    0 < ((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hδ1.le) (sq_nonneg ((n : ℝ) - 1))]

/-- **Theorem 5:** a common quantity below Nash is sustained by grim trigger iff it is at least
`leastQuantity`. -/
theorem uniform_isSubgamePerfect_iff (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q : {q : ℝ // 0 ≤ q}) (hq : q.val < symmetricQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ↔
      leastQuantity n a b k δ ≤ q.val := by
  have hD := screenDenominator_pos hn hδ1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hiff := agreement_isSubgamePerfect_iff (C := Finset.univ) (o := 0) hb hk
    Finset.univ_nonempty (Finset.card_fin n) hδ0 hδ1 hq
  rw [agreementProfile_univ, Finset.card_univ, Fintype.card_fin] at hiff
  rw [hiff, ← sub_nonneg, ← sub_nonneg (b := leastQuantity n a b k δ)]
  have hfactor : 4 * δ * (((0 : ℕ) : ℝ) + 1) * (n - ((0 : ℕ) : ℝ) - 1) * symmetricQuantity n a b k -
      (symmetricQuantity n a b k - q.val) *
        ((1 - δ) * ((n : ℝ) + 1) ^ 2 + 4 * δ * n * (((0 : ℕ) : ℝ) + 1)) =
      (((n : ℝ) + 1) ^ 2 - δ * ((n : ℝ) - 1) ^ 2) * (q.val - leastQuantity n a b k δ) := by
    have hD' := hD.ne'
    unfold symmetricQuantity leastQuantity
    push_cast
    field_simp
    ring
  rw [hfactor, mul_nonneg_iff_of_pos_left hD]

/-- However impatient the firms are, as long as `0 < δ`, some agreement under grim trigger is
subgame perfect and gives every firm more than the Nash profit. -/
theorem exists_profitable_collusion (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ q : {q : ℝ // 0 ≤ q},
      IsSubgamePerfect (game n a b k) δ
          (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ∧
        ∀ i, nashProfit n a b k < (game n a b k).payoff i (uniformProfile n q) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, hq, h⟩ := (exists_agreement_iff (C := Finset.univ) (o := 0) hb hk
    Finset.univ_nonempty (Finset.card_fin n) hδ0 hδ1).2 (by rw [Finset.card_fin]; omega)
  have hgain := agreement_gains hb hk Finset.univ_nonempty (Finset.card_fin n) hδ0 hδ1 hq h
  rw [agreementProfile_univ] at h hgain
  exact ⟨q, h, hgain⟩

/-- With no outsiders, the bound on the screen is `maxScreen`. -/
theorem maxCartelScreen_zero (hn : 2 ≤ n) (δ : ℝ) : maxCartelScreen n 0 δ = maxScreen n δ := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := (sub_pos.2 (by exact_mod_cast hn)).ne'
  rw [maxCartelScreen, maxScreen, ← mul_div_mul_left (8 * n * δ) _ hn1]
  congr 1 <;> push_cast <;> ring

/-- **Theorem 5, for the screen:** a common quantity below Nash is sustained by grim trigger iff the
markup screen, at the price it gives, reads at most `maxScreen`. -/
theorem uniform_isSubgamePerfect_iff_screen (hb : 0 < b) (hk : k < a) (hn : 2 ≤ n)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q : {q : ℝ // 0 ≤ q}) (hq : q.val < symmetricQuantity n a b k) :
    IsSubgamePerfect (game n a b k) δ
        (grimTrigger (uniformProfile n q) (symmetricProfile n a b k hb hk.le)) ↔
      markupScreen (a - b * (n * q.val)) (a - b * nashTotalQuantity n a b k)
        (a - b * monopolyQuantity a b k) ≤ maxScreen n δ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := agreement_isSubgamePerfect_iff_screen (C := Finset.univ) (o := 0) hb hk hn
    Finset.univ_nonempty (Finset.card_fin n) hδ0 hδ1 hq
  have hsum : ∑ i, (uniformProfile n q i).val = n * q.val := by
    simp only [uniformProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rwa [agreementProfile_univ, hsum, Finset.card_univ, Fintype.card_fin,
    maxCartelScreen_zero hn] at h

/-- The bound on the screen reaches the monopoly reading exactly at the critical discount factor, as
Theorem 4 says it should. -/
theorem one_le_maxScreen_iff (hn : 2 ≤ n) (hδ1 : δ < 1) :
    1 ≤ maxScreen n δ ↔ criticalDiscount n ≤ δ := by
  rw [maxScreen, one_le_div (screenDenominator_pos hn hδ1), criticalDiscount,
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

end Leancollusion
