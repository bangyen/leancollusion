/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
module

public import Leancollusion.PartialCartel
import Mathlib.Tactic

/-!
# Theorem 32: members would rather be outsiders

In Theorem 28 each outsider earns as much as the whole cartel. So a member may want to leave and let
the others collude without it. This file compares its profit before and after, when the remaining
members and all outsiders adjust to its departure.

In a market with more than two firms, leaving always pays. So the cartels of Theorem 28 need
something more than their profits to keep them together, such as the punishments of Theorem 29.

## Theorems

* `cartelEquilibrium_payoff`: a firm's profit from its own quantity.
* `outsider_payoff`: each outsider earns as much as the whole cartel.
* `leaving_pays_iff`: a member that gets an equal share gains by leaving iff there are more than two
  firms.
-/

@[expose] public section

namespace Leancollusion

open MathEconLib.Competition.Cournot

variable {n o : ℕ} {a b k : ℝ} {C : Finset (Fin n)}

/-- What firm `i` earns in a cartel equilibrium, from its own quantity. -/
theorem cartelEquilibrium_payoff (hb : 0 < b) (hk : k ≤ a) (hC : C.Nonempty) (ho : C.card + o = n)
    {q : Fin n → {q : ℝ // 0 ≤ q}} (hq : IsCartelEquilibrium n a b k C q) (i : Fin n) :
    (game n a b k).payoff i q = (q i).val * (b * cartelQuantity o a b k) := by
  have hs := cartelQuantity_mul (a := a) (k := k) o hb
  have htotal := cartelEquilibrium_total hb hk hC ho hq
  have hN : nashTotalQuantity (o + 1) a b k = (o + 1) * cartelQuantity o a b k := by
    unfold nashTotalQuantity cartelQuantity
    push_cast
    rfl
  change (q i).val * (a - b * ∑ j, (q j).val - k) = _
  rw [htotal, hN]
  linear_combination -(q i).val * hs

/-- Each outsider earns as much as the whole cartel. -/
theorem outsider_payoff (hb : 0 < b) (hk : k ≤ a) (hC : C.Nonempty) (ho : C.card + o = n)
    {q : Fin n → {q : ℝ // 0 ≤ q}} (hq : IsCartelEquilibrium n a b k C q) {i : Fin n} (hi : i ∉ C) :
    (game n a b k).payoff i q = ∑ j ∈ C, (game n a b k).payoff j q := by
  obtain ⟨h1, h2⟩ := (cartelEquilibrium_iff hb hk hC ho q).1 hq
  rw [Finset.sum_congr rfl fun j _ => cartelEquilibrium_payoff hb hk hC ho hq j, ← Finset.sum_mul,
    h1, cartelEquilibrium_payoff hb hk hC ho hq i, h2 i hi]

/-- **Theorem 32:** a member that produces an equal share of the cartel's output earns more once it
has left, and the others have adjusted, iff there are more than two firms. -/
theorem leaving_pays_iff (hb : 0 < b) (hk : k < a) (hC : 2 ≤ C.card) (ho : C.card + o = n)
    {i : Fin n} (hi : i ∈ C) {q r : Fin n → {q : ℝ // 0 ≤ q}}
    (hq : IsCartelEquilibrium n a b k C q)
    (hshare : C.card * (q i).val = cartelQuantity o a b k)
    (hr : IsCartelEquilibrium n a b k (C.erase i) r) :
    (game n a b k).payoff i q < (game n a b k).payoff i r ↔ 2 < n := by
  have hcard : (C.erase i).card + (o + 1) = n := by
    rw [Finset.card_erase_of_mem hi]
    omega
  have hC0 : C.Nonempty := ⟨i, hi⟩
  have hC1 : (C.erase i).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi]; omega)
  have hm : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
  rw [cartelEquilibrium_payoff hb hk.le hC0 ho hq, cartelEquilibrium_payoff hb hk.le hC1 hcard hr,
    ((cartelEquilibrium_iff hb hk.le hC1 hcard r).1 hr).2 i (Finset.notMem_erase i C)]
  have hs := cartelQuantity_mul (a := a) (k := k) o hb
  have ht := cartelQuantity_mul (a := a) (k := k) (o + 1) hb
  push_cast at ht
  set s := cartelQuantity o a b k
  set t := cartelQuantity (o + 1) a b k
  have hst : s * ((o : ℝ) + 2) = t * ((o : ℝ) + 3) :=
    mul_left_cancel₀ hb.ne' (by linarith)
  have hs0 : 0 < s :=
    pos_of_mul_pos_right (pos_of_mul_pos_left (hs ▸ sub_pos.2 hk) (by positivity)) hb.le
  have hgap : (t * (b * t) - (q i).val * (b * s)) * (C.card * ((o : ℝ) + 3) ^ 2) =
      b * s ^ 2 * (C.card * ((o : ℝ) + 2) ^ 2 - ((o : ℝ) + 3) ^ 2) := by
    linear_combination -(b * C.card * (t * (o + 3) + s * (o + 2))) * hst -
      b * s * ((o : ℝ) + 3) ^ 2 * hshare
  rw [← sub_pos, ← mul_pos_iff_of_pos_right (show 0 < C.card * ((o : ℝ) + 3) ^ 2 by positivity),
    hgap, mul_pos_iff_of_pos_left (by positivity), sub_pos,
    show ((o : ℝ) + 3) ^ 2 < C.card * ((o : ℝ) + 2) ^ 2 ↔ (o + 3) ^ 2 < C.card * (o + 2) ^ 2 by
      exact_mod_cast Iff.rfl]
  constructor
  · intro h
    by_contra hn
    have h1 : C.card = 2 := by omega
    have h2 : o = 0 := by omega
    rw [h1, h2] at h
    omega
  · intro h
    rcases hC.eq_or_lt with h2 | h3
    · rw [← h2]
      have : 1 ≤ o := by omega
      nlinarith
    · nlinarith [Nat.mul_le_mul_right ((o + 2) ^ 2) h3]

end Leancollusion
