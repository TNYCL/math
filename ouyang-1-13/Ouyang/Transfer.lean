module

public import Ouyang.Energy

/-! A'nın kendine yakın ötelemelerinden D'ye yakın ötelemeler elde edilir. -/

public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} [NeZero p] {A B D : Finset (ZMod p)}

theorem basic_transfer {i : ℕ} (hsub : B ⊆ layer A D 1) :
    B + layer A A i ⊆ layer A D (i + 1) := by
  intro z hz
  obtain ⟨b, hb, d, hd, rfl⟩ := mem_add.mp hz
  have h₁ := mem_layer.mp (hsub hb)
  have h₂ := mem_layer.mp hd
  have h₃ := triangle_diff (shifted A (b + d)) (shifted A b) D
  rw [← loss_between, show b + d - b = d by abel] at h₃
  rw [mem_layer]
  unfold loss at *
  omega

/-- Sıfır yönü dışında i katmanına giren her yön, bir üst katmanda bir
kaydırma daha gerektirir. Yeni yön varsa, Vosper bir ek nokta daha verir. -/
theorem layer_gain (hp : p.Prime) (hb : 2 ≤ B.card)
    (hsub : B ⊆ layer A D 1) (hnot : ∀ d, ¬ OneRun B d) (i : ℕ) :
    let q := ((layer A A i).erase 0).card
    B.card ≤ (layer A D (i + 1)).card ∧
      (q = 0 ∨ min (p - 1) (B.card + q + 1) ≤ (layer A D (i + 1)).card) := by
  have hbase := card_le_card (hsub.trans (layer_mono A D (show 1 ≤ i + 1 by omega)))
  refine ⟨hbase, ?_⟩
  have hz : 0 ∈ layer A A i := mem_layer.mpr (by rw [loss_zero]; omega)
  rw [card_erase_of_mem hz]
  by_cases he : (layer A A i).card ≤ 1
  · exact Or.inl (by omega)
  · right
    have hcard := (vosper_bound hp hb (show 2 ≤ (layer A A i).card by omega) hnot).trans
      (card_le_card (basic_transfer (i := i) hsub))
    omega

/-- Birinci katmandaki üç kaydırma, adım boyutuna karşılık gelen katmana
gönderilir. Böylece iki kez Vosper uygulanabilir. -/
theorem first_jump (hp : p.Prime) (hb : 2 ≤ B.card)
    (hsub : B ⊆ layer A D 1) (hnot : ∀ d, ¬ OneRun B d)
    {step : ℕ} (hstep : D.card + 2 ≤ A.card + step) :
    min (p - 1) (3 * B.card) ≤ (layer A D (1 + step)).card := by
  have hsmall := card_le_univ B
  rw [ZMod.card] at hsmall
  have hne : 2 ≤ (B + (-B)).card := by
    have hb' : B.Nonempty := card_pos.mp (by omega)
    have hcd := ZMod.cauchy_davenport hp hb' hb'.neg
    rw [card_neg] at hcd
    omega
  have hdiff := vosper_bound hp (P := B) (Q := -B) hb (by rwa [card_neg]) hnot
  rw [card_neg] at hdiff
  have hinc : B + (B + (-B)) ⊆ layer A D (1 + step) := by
    intro z hz
    obtain ⟨u, hu, t, ht, rfl⟩ := mem_add.mp hz
    obtain ⟨v, hv, y, hy, rfl⟩ := mem_add.mp ht
    obtain ⟨w, hw, rfl⟩ := mem_neg.mp hy
    have h₀ := mem_layer.mp (hsub hu)
    have h₁ := mem_layer.mp (hsub hv)
    have h₂ := mem_layer.mp (hsub hw)
    have h₃ := loss_three A D u v w
    rw [mem_layer, ← add_assoc]
    omega
  have htotal := (vosper_bound hp hb hne hnot).trans (card_le_card hinc)
  omega

end Ouyang
