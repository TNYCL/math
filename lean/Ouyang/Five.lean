module

public import Ouyang.Overlap

/-!
Five rows. Combine layer growth on the larger side with extra intersection counts on the
smaller side.
-/
public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

private theorem five_large_count (x : ℕ) (hx : 9 ≤ x) (hp : 2 * x + 1 ≤ p) :
    x * (x + 1) < ∑ i ∈ range (x - 1), min p (5 + (i / 3) * 8) := by
  induction x, hx using Nat.le_induction with
  | base =>
    simp only [show 9 - 1 = 8 by decide, sum_range_succ, sum_range_zero]
    omega
  | succ x hx ih =>
    have hprev := ih (by omega)
    rw [show x + 1 - 1 = x - 1 + 1 by omega, sum_range_succ,
        show (x + 1) * (x + 1 + 1) = x * (x + 1) + (2 * x + 2) by ring]
    omega

private theorem five_small_count (x : ℕ) (hx : 5 ≤ x) (hx' : x ≤ 8)
    (H : ℕ → ℕ) (h₁ : 5 ≤ H 1) (h₂ : 5 ≤ H 2) (h₃ : 8 ≤ H 3)
    (h₄ : 13 ≤ H 4) (h₅ : 13 ≤ H 5) (h₆ : 13 ≤ H 6) (h₇ : 17 ≤ H 7 ∨ x < 8) :
    x * (x + 1) < ∑ i ∈ range x, H i := by
  have hc : x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [sum_range_succ, sum_range_zero] <;> omega

private theorem impossible_five_small_side (hp : p.Prime) (hn : B.card = 5)
    (hnot : ∀ d : ZMod p, d ≠ 0 → 2 ≤ loss B B d)
    (ha : 5 ≤ A.card) (hs : A.card ≤ T.card) (hc : A.card + T.card + 1 = p)
    (hp' : 15 ≤ p) (h : Avoids A B T) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hb : B.Nonempty := card_pos.mp (by omega)
  let D := Tᶜ
  have hd : D.card = A.card + 1 := by unfold D; rw [card_compl, ZMod.card]; omega
  have hsub : B ⊆ layer A D 1 := obstruction_layer h
  have hdiff : 8 + 1 ≤ (B + (-B)).card := by
    have h₀ := ZMod.cauchy_davenport hp hb hb.neg
    rw [card_neg] at h₀
    omega
  by_cases hlarge : 9 ≤ A.card
  · have htotal := layer_test hp (step := 3) hb hsub (by omega) hdiff
    rw [hn, hd] at htotal
    exact (five_large_count A.card hlarge (by omega)).not_ge htotal
  have h₁ : 5 ≤ (layer A D 1).card := hn ▸ card_le_card hsub
  have h₂ := h₁.trans (card_le_card (layer_mono A D (show 1 ≤ 2 by decide)))
  have h₃ := improved_layer hp (B := B) (r := 2) (by omega) hnot (by omega)
    (by omega) hsub
  rw [hn] at h₃
  have h₄ := layer_iterate hp (step := 3) hb hsub (by omega) hdiff 1
  have h₇ := layer_iterate hp (step := 3) hb hsub (by omega) hdiff 2
  rw [hn] at h₄ h₇
  change min p 8 ≤ (layer A D 3).card at h₃
  change min p 13 ≤ (layer A D 4).card at h₄
  change min p 21 ≤ (layer A D 7).card at h₇
  have hl₄ : 13 ≤ (layer A D 4).card := by omega
  have hl₅ := hl₄.trans (card_le_card (layer_mono A D (show 4 ≤ 5 by decide)))
  have hl₆ := hl₄.trans (card_le_card (layer_mono A D (show 4 ≤ 6 by decide)))
  have hcount := five_small_count A.card ha (by omega) (fun i => (layer A D i).card)
    h₁ h₂ (by omega) hl₄ hl₅ hl₆
    (by omega)
  rw [layer_sum A D, hd] at hcount
  exact lt_irrefl _ hcount

/-- With five rows we can count missing sums in both directions. -/
theorem no_five_obstruction (hp : p.Prime) (hn : B.card = 5)
    (h : Obstruction A B T) : False := by
  have hnot (d : ZMod p) (hne : d ≠ 0) : 2 ≤ loss B B d := by
    by_contra! hsmall
    exact no_run_obstruction hp h (d := d) (Or.inr ⟨hne, by omega⟩)
  obtain ⟨_, _, hsize, hcap, he, hav⟩ := h
  by_cases hs : A.card ≤ T.card
  · exact impossible_five_small_side hp hn hnot (by omega) hs (by omega) (by omega) hav
  · have hdual := avoids_dual hav
    exact impossible_five_small_side hp hn hnot (by rw [card_neg]; omega)
      (by rw [card_neg, card_neg]; omega) (by rw [card_neg, card_neg]; omega)
      (by omega) hdual

/-- General result for up to five rows. -/
theorem at_most_five_rows (hp : p.Prime) (hb : B.Nonempty)
    (hsize : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hf : ValidMap A B f) (hn : B.card ≤ 5) : LowerBound A B f := by
  by_cases h4 : B.card ≤ 4
  · exact at_most_four_rows hp hb hsize hcap hf h4
  by_contra h
  obtain ⟨T, ht⟩ := obstruction_of_failure hp (card_pos.mp (by omega)) hb hsize hcap h
  exact no_five_obstruction hp (by omega) ht

end Ouyang
