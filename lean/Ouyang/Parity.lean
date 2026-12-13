module

public import Ouyang.Transfer

/-! Count nonzero directions in pairs d and −d. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B D : Finset (ZMod p)}

theorem symmetric_even (hp : p.Prime) (hodd : 2 < p) (S : Finset (ZMod p))
    (hn : 0 ∉ S) (h : ∀ z ∈ S, -z ∈ S) : S.card % 2 = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let P := S.filter fun z => z.val < (-z).val
  have hu : S = P ∪ -P := by
    ext z
    constructor
    · intro hz
      have hnz : z ≠ 0 := fun he => hn (he ▸ hz)
      let : NeZero z := ⟨hnz⟩
      have hne : z.val ≠ (-z).val := by
        have he := ZMod.val_neg_of_ne_zero z
        have hlt := ZMod.val_lt z
        have ho := hp.eq_two_or_odd
        omega
      rcases lt_or_gt_of_ne hne with h₁ | h₁
      · exact mem_union_left _ (mem_filter.mpr ⟨hz, h₁⟩)
      · exact mem_union_right _ (mem_neg.mpr ⟨-z,
          mem_filter.mpr ⟨h z hz, by simpa using h₁⟩, neg_neg z⟩)
    · intro hz
      rcases mem_union.mp hz with h₁ | h₁
      · exact (mem_filter.mp h₁).1
      · obtain ⟨x, hx, rfl⟩ := mem_neg.mp h₁
        exact h x (mem_filter.mp hx).1
  have hd : Disjoint P (-P) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_neg.mp hz'
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp hx).2
    rw [neg_neg] at h₁
    omega
  rw [hu, card_union_of_disjoint hd, card_neg]
  omega

theorem loss_self_neg (A : Finset (ZMod p)) (d : ZMod p) :
    loss A A (-d) = loss A A d := by
  have h := loss_between A 0 d
  rw [zero_sub, show shifted A 0 = A by simp [shifted], loss_reverse] at h
  exact h

theorem diff_even (hp : p.Prime) (hodd : 2 < p) (B : Finset (ZMod p)) :
    ((B + (-B)).erase 0).card % 2 = 0 := by
  apply symmetric_even hp hodd _ (notMem_erase _ _)
  intro z hz
  obtain ⟨hne, hz⟩ := mem_erase.mp hz
  obtain ⟨b, hb, t, ht, rfl⟩ := mem_add.mp hz
  obtain ⟨c, hc, rfl⟩ := mem_neg.mp ht
  exact mem_erase.mpr ⟨neg_ne_zero.mpr hne,
    mem_add.mpr ⟨c, hc, -b, mem_neg.mpr ⟨b, hb, rfl⟩, by abel⟩⟩

/-- Vosper and parity give at least 2|B|+1 differences when B is not a progression. -/
theorem many_directions (hp : p.Prime) (hsize : 2 * B.card + 1 ≤ p)
    (hb : 2 ≤ B.card) (hnot : ∀ d, ¬ OneRun B d) :
    2 * B.card + 1 ≤ (B + (-B)).card := by
  have hcd := vosper_bound hp hb (show 2 ≤ (-B).card by rwa [card_neg]) hnot
  rw [card_neg] at hcd
  have hsym := diff_even hp (by omega) B
  obtain ⟨b, hbm⟩ := card_pos.mp (show 0 < B.card by omega)
  have h₀ : 0 ∈ B + (-B) :=
    mem_add.mpr ⟨b, hbm, -b, mem_neg.mpr ⟨b, hbm, rfl⟩, by simp⟩
  rw [card_erase_of_mem h₀] at hsym
  omega

/--
If the missing sets of the rows cannot all have small pairwise intersections, some nonzero
direction has small loss.
-/
theorem direction_from_mass (ha : 1 ≤ A.card)
    {r t q : ℕ} (hd : D.card + 1 = A.card + r) (hsub : ∀ b ∈ B, loss A D b ≤ 1)
    (hcount : B.card * (r + (B.card - 1) * t) + D.card * (q * (q + 1)) <
      (2 * q + 1) * (B.card * r)) :
    ∃ d : ZMod p, d ≠ 0 ∧ loss A A d + t ≤ r := by
  obtain ⟨V, hV, hc, hgap⟩ := uniform_gaps ha hd hsub
  have hlow := mass_lower V hV hc q
  by_contra! hbad
  have hupp : pairMass B V ≤ B.card * (r + (B.card - 1) * t) := by
    have he : B.card * (r + (B.card - 1) * t) =
        ∑ _ ∈ B, (r + (B.card - 1) * t) := (sum_const_nat fun _ _ => rfl).symm
    rw [he]
    apply sum_le_sum
    intro b hbm
    rw [← add_sum_erase _ _ hbm, inter_self, hc b hbm]
    apply Nat.add_le_add_left
    have hsize : (B.card - 1) * t = ∑ _ ∈ B.erase b, t := by
      rw [← card_erase_of_mem hbm]
      exact (sum_const_nat fun _ _ => rfl).symm
    rw [hsize]
    apply sum_le_sum
    intro c hcm
    obtain ⟨hne, hcm⟩ := mem_erase.mp hcm
    have h₁ := hgap b hbm c hcm
    have h₂ := hbad (b - c) (sub_ne_zero.mpr hne.symm)
    omega
  omega

variable [NeZero p]

theorem direction_even (hp : p.Prime) (hodd : 2 < p) (A : Finset (ZMod p)) (i : ℕ) :
    ((layer A A i).erase 0).card % 2 = 0 := by
  apply symmetric_even hp hodd _ (notMem_erase _ _)
  intro z hz
  obtain ⟨hne, hz⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨neg_ne_zero.mpr hne,
    mem_layer.mpr ((loss_self_neg A z).trans_le (mem_layer.mp hz))⟩

theorem large_first_jump (hp : p.Prime) (hsize : 2 * B.card + 1 ≤ p)
    (hb : 2 ≤ B.card) (hsub : B ⊆ layer A D 1) (hnot : ∀ d, ¬ OneRun B d)
    {step : ℕ} (hstep : D.card + 2 ≤ A.card + step) :
    min (p - 1) (3 * B.card + 1) ≤ (layer A D (1 + step)).card := by
  have hdiff := many_directions hp hsize hb hnot
  have h₀ : (B + (-B)) ⊆ layer A A step := by
    intro z hz
    obtain ⟨v, hv, y, hy, rfl⟩ := mem_add.mp hz
    obtain ⟨w, hw, rfl⟩ := mem_neg.mp hy
    have h₁ := mem_layer.mp (hsub hv)
    have h₂ := mem_layer.mp (hsub hw)
    have h₃ := triangle_diff (shifted A v) D (shifted A w)
    have h₄ := card_sdiff_add_card_inter D (shifted A w)
    have h₅ := card_sdiff_add_card_inter (shifted A w) D
    rw [inter_comm] at h₄
    rw [shifted_card] at h₅
    rw [mem_layer, ← sub_eq_add_neg, loss_between]
    unfold loss at *
    omega
  have hle := card_le_card h₀
  have htotal := (vosper_bound hp hb (show 2 ≤ (layer A A step).card by omega) hnot).trans
    (card_le_card (basic_transfer (i := step) hsub))
  rw [Nat.add_comm 1 step]
  omega

end Ouyang
