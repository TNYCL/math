module

public import Ouyang.Growth
public import Mathlib.Tactic.Ring

/-! A uniform result for four rows, independent of the prime modulus. -/

public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

private theorem four_count (x : ℕ) (hx : 4 ≤ x) (hp : 2 * x ≤ p) (hp' : 10 ≤ p) :
    x * x < ∑ i ∈ range (x - 1), min p (4 + (i / 2) * 6) := by
  induction x, hx using Nat.le_induction with
  | base =>
    simp only [show 4 - 1 = 3 by decide, sum_range_succ, sum_range_zero]
    omega
  | succ x hx ih =>
    have hprev := ih (by omega)
    rw [show x + 1 - 1 = x - 1 + 1 by omega, sum_range_succ,
        show (x + 1) * (x + 1) = x * x + (2 * x + 1) by ring]
    omega

private theorem impossible_four_small (hp : p.Prime) (hn : B.card = 4)
    (ha : 4 ≤ A.card) (hs : A.card ≤ T.card) (hc : A.card + T.card = p)
    (hp' : 10 ≤ p) (h : Avoids A B T) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hb : B.Nonempty := card_pos.mp (by omega)
  have hd : Tᶜ.card = A.card := by rw [card_compl, ZMod.card]; omega
  have hdiff : 6 + 1 ≤ (B + (-B)).card := by
    have h₀ := ZMod.cauchy_davenport hp hb hb.neg
    rw [card_neg] at h₀
    omega
  have htotal := layer_test hp (step := 2) hb (obstruction_layer h) (by omega) hdiff
  rw [hn, hd] at htotal
  exact (four_count A.card ha (by omega) hp').not_ge htotal

/--
In a four-row obstruction with smaller side x the first three layers would contain at least 4,
4 and 10 shifts. Growth forces their total over all layers above x² for x ≥ 4.
-/
theorem no_four_obstruction (hp : p.Prime) (hn : B.card = 4)
    (h : Obstruction A B T) : False := by
  obtain ⟨_, _, hsize, hcap, he, hav⟩ := h
  by_cases hs : A.card ≤ T.card
  · exact impossible_four_small hp hn (by omega) hs (by omega) (by omega) hav
  · have hdual := avoids_dual hav
    exact impossible_four_small hp hn (by rw [card_neg]; omega)
      (by rw [card_neg, card_neg]; omega) (by rw [card_neg, card_neg]; omega)
      (by omega) hdual

/-- Conjecture 1.13 holds with at most four rows. -/
theorem at_most_four_rows (hp : p.Prime) (hb : B.Nonempty)
    (hsize : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hf : ValidMap A B f) (hn : B.card ≤ 4) : LowerBound A B f := by
  by_cases h3 : B.card ≤ 3
  · exact at_most_three_rows hp hb hsize hcap hf h3
  by_contra h
  obtain ⟨T, ht⟩ := obstruction_of_failure hp (card_pos.mp (by omega)) hb hsize hcap h
  exact no_four_obstruction hp (by omega) ht

end Ouyang
