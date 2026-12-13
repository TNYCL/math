module

public import Ouyang.Parity
public import Ouyang.Six

/-! Yedi satırda yönlerin çiftliği, ortak boşluklar ve katman büyümesi. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B D T : Finset (ZMod p)} {f : ZMod p → ZMod p}

private theorem seven_long (x : ℕ) (hx : 15 ≤ x) (hp : 2 * x + 3 ≤ p) :
    x * (x + 3) < ∑ i ∈ range (x - 1), min p (7 + (i / 5) * 14) := by
  induction x, hx using Nat.le_induction with
  | base =>
    simp only [show 15 - 1 = 14 by decide, sum_range_succ, sum_range_zero]
    omega
  | succ x hx ih =>
    have hprev := ih (by omega)
    rw [show x + 1 - 1 = x - 1 + 1 by omega, sum_range_succ,
        show (x + 1) * (x + 1 + 3) = x * (x + 3) + (2 * x + 4) by ring]
    omega

private theorem seven_arithmetic (x : ℕ) (H : ℕ → ℕ) (hx : 7 ≤ x) (hx' : x ≤ 14)
    (hmono : Monotone H) (h₅ : 10 ≤ H 5) (h₆ : 22 ≤ H 6)
    (h₁₀ : min (2 * x + 3) (H 5 + 14) ≤ H 10)
    (h₁₁ : 2 * x + 3 ≤ H 11)
    (hfront : let s := H 1 + H 2 + H 3 + H 4 + H 5
              38 ≤ s ∧ (x = 7 → 49 ≤ s) ∧ (x = 8 → 45 ≤ s) ∧
              (x ≤ 10 → 43 ≤ s) ∧ (x = 11 → 42 ≤ s ∧ 53 ≤ s + H 5) ∧
              (x = 12 → 42 ≤ s) ∧ (x = 13 → 39 ≤ s)) :
    x * (x + 3) < ∑ i ∈ range x, H i := by
  have h₇ := h₆.trans (hmono (show 6 ≤ 7 by decide))
  have h₈ := h₆.trans (hmono (show 6 ≤ 8 by decide))
  have h₉ := h₆.trans (hmono (show 6 ≤ 9 by decide))
  have h₁₂ := h₁₁.trans (hmono (show 11 ≤ 12 by decide))
  have h₁₃ := h₁₁.trans (hmono (show 11 ≤ 13 by decide))
  dsimp only at hfront
  have hh : x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [sum_range_succ, sum_range_zero] <;> omega

private theorem seven_prefix (x : ℕ) (H L : ℕ → ℕ) (hx : 7 ≤ x) (hx' : x ≤ 14)
    (hmono : Monotone H) (hlmono : Monotone L) (h₁ : 7 ≤ H 1)
    (hgain : ∀ i, 7 ≤ H (i + 1) ∧ (L i = 0 ∨ min 22 (7 + L i + 1) ≤ H (i + 1)))
    (heven : ∀ i, L i % 2 = 0) (hmass : 112 ≤ 5 * (L 1 + L 2 + L 3 + L 4) + 6 * (x + 3))
    (htwo : x = 7 → 0 < L 3) :
    10 ≤ H 5 ∧ (let s := H 1 + H 2 + H 3 + H 4 + H 5
                38 ≤ s ∧ (x = 7 → 49 ≤ s) ∧ (x = 8 → 45 ≤ s) ∧
                (x ≤ 10 → 43 ≤ s) ∧ (x = 11 → 42 ≤ s ∧ 53 ≤ s + H 5) ∧
                (x = 12 → 42 ≤ s) ∧ (x = 13 → 39 ≤ s)) := by
  have hstep (i j : ℕ) (hij : j = i + 1) :
      7 ≤ H j ∧ (L i = 0 ∨ min 22 (7 + L i + 1) ≤ H j) := hij.symm ▸ hgain i
  have h₂ := hstep 1 2 rfl
  have h₃ := hstep 2 3 rfl
  have h₄ := hstep 3 4 rfl
  have h₅ := hstep 4 5 rfl
  have he₁ := heven 1
  have he₂ := heven 2
  have he₃ := heven 3
  have he₄ := heven 4
  have hm₁ := hlmono (show 1 ≤ 4 by decide)
  have hm₂ := hlmono (show 2 ≤ 4 by decide)
  have hm₃ := hlmono (show 3 ≤ 4 by decide)
  have hn : 0 < L 4 := by omega
  have hH : 10 ≤ H 5 := by omega
  refine ⟨hH, ?_⟩
  dsimp only
  by_cases hlarge : 22 ≤ H 5
  · omega
  have hcap (i j : ℕ) (hij : j = i + 1) (hj : j ≤ 5) :
      7 + L i ≤ H j ∧ (L i > 0 → 8 + L i ≤ H j) := by
    have h := hstep i j hij
    have hh := hmono hj
    omega
  have hc₂ := hcap 1 2 rfl (by decide)
  have hc₃ := hcap 2 3 rfl (by decide)
  have hc₄ := hcap 3 4 rfl (by decide)
  have hc₅ := hcap 4 5 rfl (by decide)
  have hsum : 36 + (L 1 + L 2 + L 3 + L 4) ≤ H 1 + H 2 + H 3 + H 4 + H 5 := by omega
  have hseven : x = 7 → 49 ≤ H 1 + H 2 + H 3 + H 4 + H 5 := by
    intro h
    have h₀ := htwo h
    omega
  have heleven : x = 11 → 53 ≤ H 1 + H 2 + H 3 + H 4 + H 5 + H 5 := by
    intro h
    by_cases he : 11 ≤ H 5
    · omega
    · omega
  omega

private theorem impossible_seven_side (hp : p.Prime) (hn : B.card = 7)
    (hnot : ∀ d, ¬ OneRun B d) (ha : 7 ≤ A.card) (hs : A.card ≤ T.card)
    (hc : A.card + T.card + 3 = p) (hp' : 23 ≤ p) (h : Avoids A B T) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let D := Tᶜ
  let H := fun i => (layer A D i).card
  let L := fun i => ((layer A A i).erase 0).card
  have hd : D.card = A.card + 3 := by unfold D; rw [card_compl, ZMod.card]; omega
  have hb : B.Nonempty := card_pos.mp (by omega)
  have hb₂ : 2 ≤ B.card := by omega
  have hsub : B ⊆ layer A D 1 := obstruction_layer h
  have hdiff : 14 + 1 ≤ (B + (-B)).card := by
    have h₀ := many_directions hp (by omega) hb₂ hnot
    omega
  by_cases hlarge : 15 ≤ A.card
  · have htotal := layer_test hp (step := 5) hb hsub (by omega) hdiff
    rw [hn, hd] at htotal
    exact (seven_long A.card hlarge (by omega)).not_ge htotal
  have hmono : Monotone H := fun _ _ hij => card_le_card (layer_mono A D hij)
  have hlmono : Monotone L := fun _ _ hij => card_le_card
    (erase_subset_erase _ (layer_mono A A hij))
  have h₁ : 7 ≤ H 1 := hn ▸ card_le_card hsub
  have hgain (i : ℕ) : 7 ≤ H (i + 1) ∧ (L i = 0 ∨ min 22 (7 + L i + 1) ≤ H (i + 1)) := by
    have hg := layer_gain hp hb₂ hsub hnot i
    rw [hn] at hg
    change 7 ≤ H (i + 1) ∧ (L i = 0 ∨ min (p - 1) (7 + L i + 1) ≤ H (i + 1)) at hg
    omega
  have heven (i) : L i % 2 = 0 := direction_even hp (by omega) A i
  have hmass : 112 ≤ 5 * (L 1 + L 2 + L 3 + L 4) + 6 * (A.card + 3) := by
    have hh := energy_layers (r := 4) (by omega) (by omega) hsub hnot 2
    simp only [sum_range_succ, sum_range_zero, hn, hd] at hh
    change (2 * 2 + 1) * (7 * 4) ≤ 7 * 4 +
      (0 + L 1 + L 2 + L 3 + L 4) * (7 - 2) + (A.card + 3) * (2 * (2 + 1)) at hh
    omega
  have htwo (hx : A.card = 7) : 0 < L 3 := by
    obtain ⟨d, hne, hle⟩ := direction_from_mass (r := 4) (t := 1) (q := 2)
      (by omega : 1 ≤ A.card) (by omega : D.card + 1 = A.card + 4)
      (B := B) (fun b hb => mem_layer.mp (hsub hb)) (by rw [hn]; omega)
    exact card_pos.mpr ⟨d, mem_erase.mpr ⟨hne, mem_layer.mpr (by omega)⟩⟩
  obtain ⟨h₅, hfront⟩ := seven_prefix A.card H L ha (by omega) hmono hlmono h₁ hgain heven hmass htwo
  have h₆ : 22 ≤ H 6 := by
    have hh := large_first_jump hp (by omega) hb₂ hsub hnot (step := 5) (by omega)
    rw [hn] at hh
    change min (p - 1) 22 ≤ H 6 at hh
    omega
  have h₁₀ : min (2 * A.card + 3) (H 5 + 14) ≤ H 10 := by
    have hh := layer_growth hp (i := 5) (step := 5)
      (show (layer A D 5).Nonempty from card_pos.mp (show 0 < H 5 by omega))
      hb hsub (by omega)
    change min p (H 5 + (B + (-B)).card - 1) ≤ H 10 at hh
    omega
  have h₁₁ : 2 * A.card + 3 ≤ H 11 := by
    have hh := layer_iterate hp (step := 5) hb hsub (by omega) hdiff 2
    rw [hn] at hh
    change min p 35 ≤ H 11 at hh
    omega
  have heq : (∑ i ∈ range A.card, H i) = A.card * (A.card + 3) := by
    unfold H
    rw [layer_sum, hd]
  exact (seven_arithmetic A.card H ha (by omega) hmono h₅ h₆ h₁₀ h₁₁ hfront).ne heq.symm

theorem no_seven_obstruction (hp : p.Prime) (hn : B.card = 7)
    (h : Obstruction A B T) : False := by
  have hnot (d : ZMod p) (hr : OneRun B d) : False :=
    no_run_obstruction hp h (Or.inr hr)
  obtain ⟨_, _, hsize, hcap, he, hav⟩ := h
  have hp' : 23 ≤ p := by
    have hne₁ : p ≠ 21 := by rintro rfl; exact (by decide : ¬ Nat.Prime 21) hp
    have hne₂ : p ≠ 22 := by rintro rfl; exact (by decide : ¬ Nat.Prime 22) hp
    omega
  by_cases hs : A.card ≤ T.card
  · exact impossible_seven_side hp hn hnot (by omega) hs (by omega) hp' hav
  · exact impossible_seven_side hp hn hnot (by rw [card_neg]; omega)
      (by rw [card_neg, card_neg]; omega) (by rw [card_neg, card_neg]; omega)
      hp' (avoids_dual hav)

/-- Yediye kadar bütün satır sayıları için genel sonuç. -/
theorem at_most_seven_rows (hp : p.Prime) (hb : B.Nonempty)
    (hsize : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hf : ValidMap A B f) (hn : B.card ≤ 7) : LowerBound A B f := by
  by_cases h6 : B.card ≤ 6
  · exact at_most_six_rows hp hb hsize hcap hf h6
  by_contra h
  obtain ⟨T, ht⟩ := obstruction_of_failure hp (card_pos.mp (by omega)) hb hsize hcap h
  exact no_seven_obstruction hp (by omega) ht

end Ouyang
