module

public import Ouyang.Five
public import Ouyang.Transfer

/-! Altı satırda küçük boyutlar için ortak boşluklar, diğer boyutlar için katman büyümesi. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B D T : Finset (ZMod p)} {f : ZMod p → ZMod p}

private theorem six_start [NeZero p] (hp : p.Prime) (hp' : 19 ≤ p)
    (hn : B.card = 6) (hnot : ∀ d, ¬ OneRun B d)
    (hsub : B ⊆ layer A D 1) (hs : D.card = A.card + 2)
    (hx : 6 ≤ A.card) (hx' : A.card ≤ 7) :
    37 ≤ A.card + ((layer A D 1).card + (layer A D 2).card +
      (layer A D 3).card + (layer A D 4).card) := by
  have hmass := energy_layers (B := B) (r := 3) (by omega : 1 ≤ A.card)
    (by omega : D.card + 1 = A.card + 3) hsub hnot 2
  let L := fun i => ((layer A A i).erase 0).card
  let H := fun i => (layer A D i).card
  simp only [sum_range_succ, sum_range_zero, hn, hs] at hmass
  change (2 * 2 + 1) * (6 * 3) ≤ 6 * 3 +
    (0 + L 1 + L 2 + L 3) * (6 - 2) + (A.card + 2) * (2 * (2 + 1)) at hmass
  have h₁ : 6 ≤ H 1 := hn ▸ card_le_card hsub
  have hgain (i : ℕ) :
      6 ≤ H (i + 1) ∧ (L i = 0 ∨ min (p - 1) (6 + L i + 1) ≤ H (i + 1)) := by
    have h := layer_gain hp (by omega : 2 ≤ B.card) hsub hnot i
    rw [hn] at h
    exact h
  have h₂ : 6 ≤ H 2 ∧ (L 1 = 0 ∨ min (p - 1) (6 + L 1 + 1) ≤ H 2) := hgain 1
  have h₃ : 6 ≤ H 3 ∧ (L 2 = 0 ∨ min (p - 1) (6 + L 2 + 1) ≤ H 3) := hgain 2
  have h₄ : 6 ≤ H 4 ∧ (L 3 = 0 ∨ min (p - 1) (6 + L 3 + 1) ≤ H 4) := hgain 3
  change 37 ≤ A.card + (H 1 + H 2 + H 3 + H 4)
  omega

private theorem six_long (H : ℕ → ℕ) (x : ℕ) (hx : 11 ≤ x)
    (hfirst : 24 ≤ H 1 + H 2 + H 3 + H 4)
    (hmiddle : 18 ≤ H 5 ∧ 18 ≤ H 6 ∧ 18 ≤ H 7 ∧ 18 ≤ H 8)
    (hrate : ∀ i, 9 ≤ i → i < x → 2 * i + 3 ≤ H i)
    (hnine : 24 ≤ H 9 ∧ 24 ≤ H 10) :
    x * (x + 2) < ∑ i ∈ range x, H i := by
  have haux (y : ℕ) (hy : 11 ≤ y) (hle : y ≤ x) :
      y * (y + 2) < ∑ i ∈ range y, H i := by
    induction y, hy using Nat.le_induction with
    | base =>
      simp only [sum_range_succ, sum_range_zero]
      omega
    | succ y hy ih =>
      have hprev := ih (by omega)
      have hh := hrate y (by omega) hle
      rw [sum_range_succ, show (y + 1) * (y + 1 + 2) = y * (y + 2) + (2 * y + 3) by ring]
      omega
  exact haux x hx le_rfl

private theorem six_short (H : ℕ → ℕ) (x : ℕ) (hx : 6 ≤ x) (hx' : x ≤ 10)
    (hfirst : 27 ≤ H 1 + H 2 + H 3 + H 4)
    (hsmall : x ≤ 7 → 37 ≤ x + (H 1 + H 2 + H 3 + H 4))
    (hmiddle : 18 ≤ H 5 ∧ 18 ≤ H 6 ∧ 18 ≤ H 7)
    (hend : 9 ≤ x → 20 ≤ H 8 ∧ 20 ≤ H 9) :
    x * (x + 2) < ∑ i ∈ range x, H i := by
  have hsplit : x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by omega
  rcases hsplit with rfl | rfl | rfl | rfl | rfl <;>
    simp only [sum_range_succ, sum_range_zero] <;> omega

private theorem impossible_six_side (hp : p.Prime) (hn : B.card = 6)
    (hnot : ∀ d, ¬ OneRun B d) (ha : 6 ≤ A.card) (hs : A.card ≤ T.card)
    (hc : A.card + T.card + 2 = p) (hp' : 19 ≤ p) (h : Avoids A B T) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let D := Tᶜ
  let H := fun i => (layer A D i).card
  have hd : D.card = A.card + 2 := by unfold D; rw [card_compl, ZMod.card]; omega
  have hb : B.Nonempty := card_pos.mp (by omega)
  have hb₂ : 2 ≤ B.card := by omega
  have hsub : B ⊆ layer A D 1 := obstruction_layer h
  have hdiff : 11 + 1 ≤ (B + (-B)).card := by
    have hh := vosper_bound hp hb₂ (show 2 ≤ (-B).card by rwa [card_neg]) hnot
    rw [card_neg] at hh
    omega
  have hmono (i j : ℕ) (hij : i ≤ j) : H i ≤ H j := card_le_card (layer_mono A D hij)
  have h₁ : 6 ≤ H 1 := hn ▸ card_le_card hsub
  have h₂ : 6 ≤ H 2 := h₁.trans (hmono 1 2 (by decide))
  have h₃ : 6 ≤ H 3 := h₁.trans (hmono 1 3 (by decide))
  have h₄ : 6 ≤ H 4 := h₁.trans (hmono 1 4 (by decide))
  have h₅ : 18 ≤ H 5 := by
    have hh := first_jump hp hb₂ hsub hnot (step := 4) (by omega)
    rw [hn] at hh
    change min (p - 1) 18 ≤ H 5 at hh
    omega
  have h₆ := h₅.trans (hmono 5 6 (by decide))
  have h₇ := h₅.trans (hmono 5 7 (by decide))
  have h₈ := h₅.trans (hmono 5 8 (by decide))
  have hrate (i : ℕ) (hi : 9 ≤ i) (hi' : i < A.card) : 2 * i + 3 ≤ H i := by
    have hh := layer_iterate hp (step := 4) hb hsub (by omega) hdiff ((i - 1) / 4)
    rw [hn] at hh
    exact le_trans (by omega : 2 * i + 3 ≤ min p (6 + (i - 1) / 4 * 11))
      (hh.trans (hmono _ _ (by omega)))
  have heq : (∑ i ∈ range A.card, H i) = A.card * (A.card + 2) := by
    unfold H
    rw [layer_sum, hd]
  by_cases hx : 11 ≤ A.card
  · have h₉ : 24 ≤ H 9 := by
      have hh := layer_iterate hp (step := 4) hb hsub (by omega) hdiff 2
      rw [hn] at hh
      change min p 28 ≤ H 9 at hh
      omega
    have h₁₀ := h₉.trans (hmono 9 10 (by decide))
    exact (six_long H A.card hx (by omega) ⟨h₅, h₆, h₇, h₈⟩ hrate ⟨h₉, h₁₀⟩).ne heq.symm
  · have hstrong : 9 ≤ H 4 := by
      have hnf (d : ZMod p) (hne : d ≠ 0) : 2 ≤ loss B B d := by
        by_contra! hlt
        exact hnot d ⟨hne, by omega⟩
      have hh := improved_layer hp (r := 3) hb₂ hnf (by omega) (by rw [hn]; omega) hsub
      rw [hn] at hh
      change min p 9 ≤ H 4 at hh
      omega
    have hend (h₉ : 9 ≤ A.card) : 20 ≤ H 8 ∧ 20 ≤ H 9 := by
      have hh := layer_growth hp (i := 4) (step := 4)
        (show (layer A D 4).Nonempty from card_pos.mp (by change 0 < H 4; omega))
        hb hsub (by omega)
      change min p (H 4 + (B + (-B)).card - 1) ≤ H 8 at hh
      have h₈' : 20 ≤ H 8 := by omega
      exact ⟨h₈', h₈'.trans (hmono 8 9 (by decide))⟩
    exact (six_short H A.card ha (by omega) (by omega)
      (six_start hp hp' hn hnot hsub hd ha) ⟨h₅, h₆, h₇⟩ hend).ne heq.symm

theorem no_six_obstruction (hp : p.Prime) (hn : B.card = 6)
    (h : Obstruction A B T) : False := by
  have hnot (d : ZMod p) (hr : OneRun B d) : False :=
    no_run_obstruction hp h (Or.inr hr)
  obtain ⟨_, _, hsize, hcap, he, hav⟩ := h
  have hp' : 19 ≤ p := by
    have hne : p ≠ 18 := by rintro rfl; exact (by decide : ¬ Nat.Prime 18) hp
    omega
  by_cases hs : A.card ≤ T.card
  · exact impossible_six_side hp hn hnot (by omega) hs (by omega) hp' hav
  · exact impossible_six_side hp hn hnot (by rw [card_neg]; omega)
      (by rw [card_neg, card_neg]; omega) (by rw [card_neg, card_neg]; omega)
      hp' (avoids_dual hav)

/-- Altıya kadar bütün satır sayıları için genel sonuç. -/
theorem at_most_six_rows (hp : p.Prime) (hb : B.Nonempty)
    (hsize : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hf : ValidMap A B f) (hn : B.card ≤ 6) : LowerBound A B f := by
  by_cases h5 : B.card ≤ 5
  · exact at_most_five_rows hp hb hsize hcap hf h5
  by_contra h
  obtain ⟨T, ht⟩ := obstruction_of_failure hp (card_pos.mp (by omega)) hb hsize hcap h
  exact no_six_obstruction hp (by omega) ht

end Ouyang
