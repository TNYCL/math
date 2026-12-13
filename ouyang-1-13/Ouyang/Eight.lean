module

public import Ouyang.StrongMass
public import Ouyang.Linear
public import Ouyang.Seven

/-! Sekiz satır için bütün asal sayılarda geçerli ispat. -/
public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T X Y : Finset (ZMod p)} {f : ZMod p → ZMod p}

private theorem eight_front (x : ℕ) (H L M : ℕ → ℕ)
    (hn : 8 ≤ H 1)
    (hstep : ∀ i, 8 ≤ H (i+1) ∧ (L i = 0 ∧ M i = 0 ∨
      12 ≤ H (i+1) ∧ M i + 8 ≤ (H (i+1)-8)*5))
    (hl : 0 < L 5) (hl' : x ≤ 13 → 0 < L 4 ∧ 0 < L 5)
    (h₂ : 200 ≤ 40 + (∑ i ∈ range 5, M (i+1)) + (x+4)*6)
    (h₃ : 280 ≤ 40 + (∑ i ∈ range 5, M (i+1)) + (x+4)*12) :
    (x ≤ 13 → 12 ≤ H 5 ∧ 12 ≤ H 6) ∧
      408 ≤ 5*(H 1+H 2+H 3+H 4+H 5+H 6) + (x+4)*6 ∧
      (x = 8 → 352 ≤ 5*(H 1+H 2+H 3+H 4+H 5+H 6)) := by
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd] at h₂ h₃
  have h (i j) (he : j = i+1) : 40 + M i ≤ 5 * H j ∧
      (0 < L i → 48 + M i ≤ 5 * H j ∧ 12 ≤ H j) := by
    have h₀ := hstep i
    rw [← he] at h₀
    omega
  have h₁ := h 1 2 rfl
  have h₂' := h 2 3 rfl
  have h₃' := h 3 4 rfl
  have h₄ := h 4 5 rfl
  have h₅ := h 5 6 rfl
  constructor
  · intro h'
    have := hl' h'
    omega
  constructor
  · omega
  · intro h'
    have := hl' (by omega)
    omega

private theorem eight_budget (x : ℕ) (H : ℕ → ℕ) (hx : 8 ≤ x) (hx' : x ≤ 16)
    (hmono : Monotone H) (h₇ : 26 ≤ H 7) (h₁₁ : x ≤ 13 → 28 ≤ H 11)
    (h₁₃ : 14 ≤ x → 37 ≤ H 13)
    (hfront : 408 ≤ 5*(H 1+H 2+H 3+H 4+H 5+H 6) + (x+4)*6)
    (h₈ : x = 8 → 352 ≤ 5*(H 1+H 2+H 3+H 4+H 5+H 6)) :
    x * (x+4) < ∑ i ∈ range x, H i := by
  have h8 := hmono (show 7 ≤ 8 by decide)
  have h9 := hmono (show 8 ≤ 9 by decide)
  have h10 := hmono (show 9 ≤ 10 by decide)
  have h11 := hmono (show 10 ≤ 11 by decide)
  have h12 := hmono (show 11 ≤ 12 by decide)
  have h14 := hmono (show 13 ≤ 14 by decide)
  have h15 := hmono (show 14 ≤ 15 by decide)
  have h : x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [sum_range_succ,sum_range_zero] <;> omega

private theorem eight_bounds (hp : p.Prime) (h : 24 ≤ p) :
    29 ≤ p ∧ (32 ≤ p → 37 ≤ p) := by
  have h₁ : p ≠ 24 := by rintro rfl; exact (by decide : ¬ Nat.Prime 24) hp
  have h₂ : p ≠ 25 := by rintro rfl; exact (by decide : ¬ Nat.Prime 25) hp
  have h₃ : p ≠ 26 := by rintro rfl; exact (by decide : ¬ Nat.Prime 26) hp
  have h₄ : p ≠ 27 := by rintro rfl; exact (by decide : ¬ Nat.Prime 27) hp
  have h₅ : p ≠ 28 := by rintro rfl; exact (by decide : ¬ Nat.Prime 28) hp
  have h₆ : p ≠ 32 := by rintro rfl; exact (by decide : ¬ Nat.Prime 32) hp
  have h₇ : p ≠ 33 := by rintro rfl; exact (by decide : ¬ Nat.Prime 33) hp
  have h₈ : p ≠ 34 := by rintro rfl; exact (by decide : ¬ Nat.Prime 34) hp
  have h₉ : p ≠ 35 := by rintro rfl; exact (by decide : ¬ Nat.Prime 35) hp
  have h₁₀ : p ≠ 36 := by rintro rfl; exact (by decide : ¬ Nat.Prime 36) hp
  omega

private theorem no_eight_side (hp : p.Prime) (ho : Obstruction A B T) (hn : B.card = 8)
    (hx : 8 ≤ X.card) (hy : X.card ≤ Y.card) (he : X.card + Y.card + 4 = p)
    (h : Avoids X B Y) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let D := Yᶜ
  let H := fun i => (layer X D i).card
  let C := fun i => (layer X X i).erase 0
  let L := fun i => (C i).card
  let M := fun i => difference_mass B (C i)
  have hlin := linear_side hp (by omega) (show B.card ≤ X.card by omega) hy (by omega) h
  have hx' : X.card ≤ 16 := by omega
  have hp' : 24 ≤ p := by have := ho.2.2.1; have := ho.2.2.2.1; omega
  obtain ⟨hbig,hbigger⟩ := eight_bounds hp hp'
  have hd : D.card = X.card + 4 := by rw [show D = Yᶜ from rfl,card_compl,ZMod.card]; omega
  have hsub : B ⊆ layer X D 1 := obstruction_layer h
  have h₁ : 8 ≤ H 1 := hn ▸ card_le_card hsub
  have hmono : Monotone H := fun _ _ h => card_le_card (layer_mono X D h)
  have hstep (i) := strong_layer_mass hp ho (by omega) hbig hsub i
  have h₇ : 26 ≤ H 7 := by
    have h₀ := strong_jump hp ho (by omega) hsub (k := 6) (by omega)
    rw [hn] at h₀
    exact (show 26 ≤ min (p-3) (3*8+2) by omega).trans h₀
  have hdir (t : ℕ) (hcount : 40 + 56*t + (X.card+4)*6 < 200) : 0 < L (5-t) := by
    obtain ⟨d,hd',hle⟩ := direction_from_mass (show 1 ≤ X.card by omega)
      (r := 5) (t := t) (q := 2) (show D.card+1=X.card+5 by omega)
      (fun b hb => mem_layer.mp (hsub hb)) (by rw [hn,hd]; omega)
    exact card_pos.mpr ⟨d,mem_erase.mpr ⟨hd',mem_layer.mpr (by omega)⟩⟩
  have hL : 0 < L 5 := hdir 0 (by omega)
  have hL' (h : X.card ≤ 13) : 0 < L 4 ∧ 0 < L 5 := ⟨hdir 1 (by omega),hL⟩
  obtain ⟨V,hV,hc,hgap⟩ := uniform_gaps (show 1 ≤ X.card by omega)
    (r := 5) (show D.card + 1 = X.card + 5 by omega)
    (fun b hb => mem_layer.mp (hsub hb))
  have hmass (q : ℕ) := (mass_lower V hV hc q).trans
    (Nat.add_le_add_right (detailed_upper V hc hgap) (D.card * (q * (q+1))))
  have h₂ := hmass 2
  have h₃ := hmass 3
  rw [hn,hd] at h₂ h₃
  have hstep' (i) : 8 ≤ H (i+1) ∧ (L i = 0 ∧ M i = 0 ∨
      12 ≤ H (i+1) ∧ M i + 8 ≤ (H (i+1)-8)*5) := by
    have hh := hstep i
    dsimp only at hh
    rw [hn] at hh
    exact hh
  obtain ⟨hfront,hbudget,h8⟩ := eight_front X.card H L M h₁ hstep' hL hL' h₂ h₃
  have hdiff : 17 ≤ (B + (-B)).card := by
    have hh := many_directions hp (B := B) (by omega) (by omega)
      (fun _ h => no_run_obstruction hp ho (.inr h))
    omega
  have hg (i) (hi : 1 ≤ i) : min p (H i + 16) ≤ H (i+6) := by
    have hne := card_pos.mp (h₁.trans (hmono hi) |>.trans' (by decide : 0 < 8))
    have hh := layer_growth hp hne ho.2.1 hsub (step := 6) (by omega)
    change min p (H i + (B + (-B)).card - 1) ≤ H (i+6) at hh
    omega
  have h11 : X.card ≤ 13 → 28 ≤ H 11 := by
    intro h'
    have := (hfront h').1
    have : min p (H 5 + 16) ≤ H 11 := hg 5 (by decide)
    omega
  have h13 : 14 ≤ X.card → 37 ≤ H 13 := by
    intro h'
    have := hbigger (by omega)
    have : min p (H 7 + 16) ≤ H 13 := hg 7 (by decide)
    omega
  have hlt := eight_budget X.card H hx hx' hmono h₇ h11 h13 hbudget h8
  have hsum : (∑ i ∈ range X.card, H i) = X.card * (X.card+4) := by
    rw [← hd]
    exact layer_sum X D
  exact hlt.ne hsum.symm

theorem no_eight_obstruction (hp : p.Prime) (hn : B.card = 8) (ho : Obstruction A B T) :
    False := by
  have ⟨_,_,hs,hcap,he,h⟩ := ho
  by_cases ht : A.card ≤ T.card
  · exact no_eight_side hp ho hn (by omega) ht (by omega) h
  · exact no_eight_side hp ho hn (by rw [card_neg]; omega) (by rw [card_neg,card_neg]; omega)
      (by rw [card_neg,card_neg]; omega) (avoids_dual h)

/-- Sekiz veya daha az satır olduğunda ana eşitsizlik doğrudur. -/
theorem at_most_eight_rows (hp : p.Prime) (hb : B.Nonempty)
    (hs : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hf : ValidMap A B f) (hn : B.card ≤ 8) : LowerBound A B f := by
  by_cases h : B.card ≤ 7
  · exact at_most_seven_rows hp hb hs hcap hf h
  by_contra hbad
  obtain ⟨T,ht⟩ := obstruction_of_failure hp (card_pos.mp (by omega)) hb hs hcap hbad
  exact no_eight_obstruction hp (by omega) ht

end Ouyang
