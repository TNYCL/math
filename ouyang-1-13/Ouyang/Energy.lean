module

public import Ouyang.Vosper
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
Satır çiftlerinin kaçırdığı ortak konumları iki kez sayıyoruz.
Bir konum t satırdan eksikse, sıralı satır çiftlerine t² katkıda bulunur.
-/

@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B D : Finset (ZMod p)}

theorem loss_between (A : Finset (ZMod p)) (u v : ZMod p) :
    loss A A (u - v) = (shifted A u \ shifted A v).card := by
  have h := shift_pair A 0 u v
  rw [zero_add, show shifted A 0 = A by simp [shifted], ← sub_eq_add_neg] at h
  exact h

theorem loss_zero (A : Finset (ZMod p)) : loss A A 0 = 0 := by
  simp [loss, shifted]

/-- Boş yerleri saymadan önce her satırdan tam |A|−1 nokta seçeriz.
Böylece ilk halinde hiç kaybı olmayan satırlar da aynı boyutu alır. -/
theorem uniform_gaps (ha : 1 ≤ A.card) {r : ℕ}
    (hd : D.card + 1 = A.card + r) (hsub : ∀ b ∈ B, loss A D b ≤ 1) :
    ∃ V : ZMod p → Finset (ZMod p),
      (∀ b ∈ B, V b ⊆ D) ∧ (∀ b ∈ B, (V b).card = r) ∧
      ∀ b ∈ B, ∀ c ∈ B, loss A A (b - c) + (V b ∩ V c).card ≤ r + 1 := by
  classical
  have hex (b : ZMod p) : ∃ W : Finset (ZMod p), b ∈ B →
      W ⊆ shifted A b ∩ D ∧ W.card = A.card - 1 := by
    by_cases hb : b ∈ B
    · have h₁ := hsub b hb
      unfold loss at h₁
      have h₂ := card_sdiff_add_card_inter (shifted A b) D
      rw [shifted_card] at h₂
      obtain ⟨W, hw, hc⟩ := exists_subset_card_eq
        (show A.card - 1 ≤ (shifted A b ∩ D).card by omega)
      exact ⟨W, fun _ => ⟨hw, hc⟩⟩
    · exact ⟨∅, fun h => (hb h).elim⟩
  choose W hw using hex
  let V := fun b => D \ W b
  have hD (b) (hb : b ∈ B) : W b ⊆ D := (hw b hb).1.trans inter_subset_right
  have hA (b) (hb : b ∈ B) : W b ⊆ shifted A b := (hw b hb).1.trans inter_subset_left
  have hcard (b) (hb : b ∈ B) : (V b).card = r := by
    unfold V
    rw [card_sdiff_of_subset (hD b hb), (hw b hb).2]
    omega
  refine ⟨V, fun _ _ => sdiff_subset, hcard, ?_⟩
  intro b hb c hc
  have hinc : W b \ shifted A c ⊆ V c \ V b := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hD b hb hz₁, fun h => hz₂ (hA c hc h)⟩,
      fun h => (mem_sdiff.mp h).2 hz₁⟩
  have h₁ := triangle_diff (shifted A b) (W b) (shifted A c)
  rw [card_sdiff_of_subset (hA b hb), (hw b hb).2, shifted_card] at h₁
  have h₂ := card_le_card hinc
  have h₃ := card_sdiff_add_card_inter (V c) (V b)
  rw [hcard c hc, inter_comm] at h₃
  rw [loss_between]
  omega

/-- Toplam kesişim, aynı satırın kendisiyle kesişimini de içerir. -/
def pairMass (B : Finset (ZMod p)) (V : ZMod p → Finset (ZMod p)) :=
  ∑ b ∈ B, ∑ c ∈ B, (V b ∩ V c).card

private theorem count_pairs (V : ZMod p → Finset (ZMod p)) (hsub : ∀ b ∈ B, V b ⊆ D) :
    pairMass B V =
      ∑ z ∈ D, ((B.filter fun b => z ∈ V b).card) * ((B.filter fun b => z ∈ V b).card) := by
  have he (b) (hb : b ∈ B) (c : ZMod p) : (V b ∩ V c).card =
      ∑ z ∈ D, (if z ∈ V b then 1 else 0) * (if z ∈ V c then 1 else 0) := by
    have hset : V b ∩ V c = D.filter (fun z => z ∈ V b ∧ z ∈ V c) := by
      ext z
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨hsub b hb h.1, h⟩, And.right⟩
    rw [hset, card_filter]
    apply sum_congr rfl
    intro z _
    by_cases hb₁ : z ∈ V b <;> by_cases hc₁ : z ∈ V c <;> simp [hb₁, hc₁]
  unfold pairMass
  calc
    _ = ∑ b ∈ B, ∑ z ∈ D, ∑ c ∈ B,
        (if z ∈ V b then 1 else 0) * (if z ∈ V c then 1 else 0) := by
      apply sum_congr rfl
      intro b hb
      rw [sum_comm (s := D)]
      exact sum_congr rfl (fun c _ => he b hb c)
    _ = _ := by
      rw [sum_comm]
      simp only [card_filter, sum_mul]
      simp only [mul_sum]

private theorem count_points (V : ZMod p → Finset (ZMod p)) (hsub : ∀ b ∈ B, V b ⊆ D)
    {r : ℕ} (hcard : ∀ b ∈ B, (V b).card = r) :
    (∑ z ∈ D, (B.filter fun b => z ∈ V b).card) = B.card * r := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro b hb
  have he : D.filter (fun z => z ∈ V b) = V b := by
    ext z
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hsub b hb h, h⟩⟩
  rw [← card_filter, he, hcard b hb]

/-- t² ≥ (2q+1)t−q(q+1) eşitsizliğinin her konumda toplanmış hali. -/
theorem mass_lower (V : ZMod p → Finset (ZMod p)) (hsub : ∀ b ∈ B, V b ⊆ D)
    {r : ℕ} (hcard : ∀ b ∈ B, (V b).card = r) (q : ℕ) :
    (2 * q + 1) * (B.card * r) ≤ pairMass B V + D.card * (q * (q + 1)) := by
  rw [count_pairs V hsub, ← count_points V hsub hcard, mul_sum]
  have ht : D.card * (q * (q + 1)) = ∑ _z ∈ D, q * (q + 1) :=
    (sum_const_nat (fun _ _ => rfl)).symm
  rw [ht, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  let t := (B.filter fun b => z ∈ V b).card
  change (2 * q + 1) * t ≤ t * t + q * (q + 1)
  rcases le_or_gt t q with hle | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk]
    nlinarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show q + 1 ≤ t from hgt)
    rw [hk]
    nlinarith


private theorem direction_count (B : Finset (ZMod p)) (d : ZMod p) :
    (∑ b ∈ B, ∑ c ∈ B, if b - c = d then 1 else 0) = (B ∩ shifted B d).card := by
  have he : B ∩ shifted B d = B.filter (fun b => b - d ∈ B) := by
    ext z
    simp only [mem_inter, mem_filter, shifted, mem_image]
    rw [show (∃ a ∈ B, a + d = z) ↔ z - d ∈ B from
      ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun h => ⟨_, h, sub_add_cancel _ _⟩⟩]
  rw [he, card_filter]
  apply sum_congr rfl
  intro b _
  have eq (c : ZMod p) : b - c = d ↔ c = b - d := by
    constructor
    · rintro rfl
      abel
    · rintro rfl
      abel
  simp [eq]

private theorem off_diagonal_count (B C : Finset (ZMod p))
    (hzero : (0 : ZMod p) ∉ C) (hnot : ∀ d, ¬ OneRun B d) :
    (∑ b ∈ B, ∑ c ∈ B, if b - c ∈ C then 1 else 0) ≤ C.card * (B.card - 2) := by
  have he (b c : ZMod p) :
      (if b - c ∈ C then 1 else 0) = ∑ d ∈ C, if b - c = d then 1 else 0 := by simp
  simp_rw [he]
  have hs (b : ZMod p) :
      (∑ c ∈ B, ∑ d ∈ C, if b - c = d then 1 else 0) =
      ∑ d ∈ C, ∑ c ∈ B, if b - c = d then 1 else 0 := sum_comm
  simp_rw [hs]
  rw [sum_comm]
  have hsum : C.card * (B.card - 2) = ∑ _ ∈ C, (B.card - 2) :=
    (sum_const_nat (fun _ _ => rfl)).symm
  rw [hsum]
  apply sum_le_sum
  intro d hd
  rw [direction_count]
  have hne : d ≠ 0 := fun he₀ => hzero (he₀ ▸ hd)
  have hl : 2 ≤ loss B B d := by
    by_contra! hh
    exact hnot d ⟨hne, by omega⟩
  have hdiff := card_sdiff_add_card_inter (shifted B d) B
  rw [shifted_card, inter_comm] at hdiff
  unfold loss at hl
  omega

variable [NeZero p]

/-- C içindeki farkları veren sıralı satır çiftleri. -/
def difference_mass (B C : Finset (ZMod p)) :=
  ∑ b ∈ B, ∑ c ∈ B, if b - c ∈ C then 1 else 0

/-- Her iyi yöndeki her katkıyı, o yöndeki satır çiftlerinin sayısıyla
sınırlarız. Sıfır farkı yalnızca köşegen teriminde sayılır. -/
theorem detailed_upper (V : ZMod p → Finset (ZMod p))
    {r : ℕ} (hcard : ∀ b ∈ B, (V b).card = r)
    (hgap : ∀ b ∈ B, ∀ c ∈ B, loss A A (b - c) + (V b ∩ V c).card ≤ r + 1) :
    pairMass B V ≤ B.card * r +
      ∑ i ∈ range r, difference_mass B ((layer A A (i + 1)).erase 0) := by
  let F := fun i => (layer A A (i + 1)).erase 0
  let val := fun (b c : ZMod p) (i : ℕ) => if b - c ∈ F i then 1 else 0
  have hver (b) (hb : b ∈ B) (c) (hc : c ∈ B) :
      (V b ∩ V c).card ≤ (if b = c then r else 0) + ∑ i ∈ range r, val b c i := by
    by_cases he : b = c
    · subst c
      simp [hcard b hb]
    · have h₀ := sub_ne_zero.mpr he
      have hj := hgap b hb c hc
      have hle := (card_le_card (inter_subset_left (s₁ := V b) (s₂ := V c))).trans_eq (hcard b hb)
      have hi : (range r).filter (fun i => b - c ∈ F i) = Ico (loss A A (b - c) - 1) r := by
        ext i
        simp only [F, mem_erase, mem_layer, mem_filter, mem_range, mem_Ico]
        constructor
        · rintro ⟨h₁, _, h₂⟩
          exact ⟨by omega, h₁⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨h₂, h₀, by omega⟩
      unfold val
      rw [← card_filter, hi, Nat.card_Ico, ite_eq_right he]
      omega
  have htotal : pairMass B V ≤ ∑ b ∈ B, ∑ c ∈ B,
      ((if b = c then r else 0) + ∑ i ∈ range r, val b c i) :=
    sum_le_sum (fun b hb => sum_le_sum (fun c hc => hver b hb c hc))
  have hdiag : (∑ b ∈ B, ∑ c ∈ B, if b = c then r else 0) = B.card * r := by
    apply sum_const_nat
    intro b hb
    simp [hb]
  simp only [sum_add_distrib] at htotal
  rw [hdiag] at htotal
  refine htotal.trans (Nat.add_le_add_left ?_ _)
  have hs (b : ZMod p) :
      (∑ c ∈ B, ∑ i ∈ range r, val b c i) = ∑ i ∈ range r, ∑ c ∈ B, val b c i := sum_comm
  simp_rw [hs]
  rw [sum_comm]
  exact le_rfl

theorem mass_upper (V : ZMod p → Finset (ZMod p))
    {r : ℕ} (hcard : ∀ b ∈ B, (V b).card = r) (hnot : ∀ d, ¬ OneRun B d)
    (hgap : ∀ b ∈ B, ∀ c ∈ B, loss A A (b - c) + (V b ∩ V c).card ≤ r + 1) :
    pairMass B V ≤ B.card * r +
      (∑ i ∈ range r, ((layer A A (i + 1)).erase 0).card) * (B.card - 2) := by
  let F := fun i => (layer A A (i + 1)).erase 0
  refine (detailed_upper V hcard hgap).trans (Nat.add_le_add_left ?_ _)
  rw [sum_mul]
  exact sum_le_sum (fun i _ => off_diagonal_count B (F i) (notMem_erase _ _) hnot)

/-- Ortak boşluklar, iyi farkların sayısı için bir alt sınır verir. -/
theorem energy_layers (ha : 1 ≤ A.card) {r : ℕ}
    (hd : D.card + 1 = A.card + r) (hsub : B ⊆ layer A D 1)
    (hnot : ∀ d, ¬ OneRun B d) (q : ℕ) :
    (2 * q + 1) * (B.card * r) ≤ B.card * r +
      (∑ i ∈ range r, ((layer A A (i + 1)).erase 0).card) * (B.card - 2)
      + D.card * (q * (q + 1)) := by
  obtain ⟨V, hV, hc, hgap⟩ := uniform_gaps ha hd (fun u hu => mem_layer.mp (hsub hu))
  exact (mass_lower V hV hc q).trans (Nat.add_le_add_right (mass_upper V hc hnot hgap) _)

end Ouyang
