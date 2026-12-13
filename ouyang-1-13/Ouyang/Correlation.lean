module

public import Ouyang.Energy

/-! Ortak farkları ve kesişimleri aynı dörtlüleri iki kez sayarak ilişkilendiriyoruz. -/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} {A B T : Finset (ZMod p)}

/-- A kümesinden T kümesine b farkıyla giden sıralı çiftlerin sayısı. -/
def hits (A T : Finset (ZMod p)) (b : ZMod p) :=
  (A.filter fun a => a + b ∈ T).card

theorem hits_inter (A T : Finset (ZMod p)) (b : ZMod p) :
    hits A T b = (shifted A b ∩ T).card := by
  have he : shifted A b ∩ T = shifted (A.filter fun a => a + b ∈ T) b := by
    ext s
    simp only [shifted, mem_inter, mem_image, mem_filter]
    exact ⟨fun ⟨⟨a, ha, eq⟩, ht⟩ => ⟨a, ⟨ha, by rwa [eq]⟩, eq⟩,
      fun ⟨a, ⟨ha, ht⟩, eq⟩ => ⟨⟨a, ha, eq⟩, by rwa [← eq]⟩⟩
  rw [he, shifted_card]
  rfl

theorem hits_le (A T : Finset (ZMod p)) (b : ZMod p) : hits A T b ≤ A.card :=
  card_filter_le _ _

@[simp] theorem hits_zero (A : Finset (ZMod p)) : hits A A 0 = A.card := by
  simp [hits]

theorem hits_loss (A T : Finset (ZMod p)) (b : ZMod p) :
    hits A T b + loss A T b = A.card := by
  rw [hits_inter, Nat.add_comm, loss, card_sdiff_add_card_inter, shifted_card]

/-- Ortak nokta sayısı, hangi küme kaydırılırsa kaydırılsın aynı miktarda değişebilir. -/
theorem hits_shift (A T : Finset (ZMod p)) (b u : ZMod p) :
    hits A T (b + u) ≤ hits A T b + loss A A u ∧
    hits A T (b + u) ≤ hits A T b + loss T T u := by
  have h₁ := triangle_diff (shifted A b) (shifted A (b + u)) T
  rw [← loss_between, show b - (b + u) = -u by abel] at h₁
  have h₂ := triangle_diff (shifted A (b + u)) T (shifted T u)
  have h₃ : (shifted A (b + u) \ shifted T u).card = loss A T b := by
    have hset : shifted A (b + u) \ shifted T u = shifted (shifted A b \ T) u := by
      ext y
      simp only [shifted, mem_sdiff, mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hn⟩
        exact ⟨a + b, ⟨⟨a, ha, rfl⟩, fun h => hn ⟨_, h, add_assoc _ _ _⟩⟩, add_assoc _ _ _⟩
      · rintro ⟨_, ⟨⟨a, ha, rfl⟩, hn⟩, rfl⟩
        exact ⟨⟨a, ha, (add_assoc _ _ _).symm⟩,
          fun ⟨t, ht, he⟩ => hn ((add_right_cancel he) ▸ ht)⟩
    rw [hset, shifted_card]
    rfl
  have h₄ : loss A A (-u) = loss A A u := by
    have he := loss_between A 0 u
    rwa [zero_sub, show shifted A 0 = A by simp [shifted], loss_reverse] at he
  rw [h₄] at h₁
  rw [h₃, loss_reverse] at h₂
  have h₅ := hits_loss A T b
  have h₆ := hits_loss A T (b + u)
  unfold loss at *
  omega

variable [NeZero p]

/-- Gruplanmış farkların ağırlıklı toplamı. -/
theorem hits_weighted (A T : Finset (ZMod p)) (w : ZMod p → ℕ) :
    (∑ u : ZMod p, hits A T u * w u) = ∑ a ∈ A, ∑ t ∈ T, w (t - a) := by
  simp only [hits, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter]
  apply sum_bij' (fun u _ => a + u) (fun t _ => t - a)
  · exact fun u hu => (mem_filter.mp hu).2
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, by simpa⟩
  · intro u _
    abel
  · intro t _
    abel
  · intro u _
    rw [add_sub_cancel_left]

theorem hits_sum (A T : Finset (ZMod p)) :
    (∑ b : ZMod p, hits A T b) = A.card * T.card := by
  simpa using hits_weighted A T (fun _ => 1)

/-- a + b = t ve a' + b = t' eşitliklerini önce b'ye, sonra
t' − t = a' − a ortak farkına göre sayarız. -/
theorem hits_energy (A T : Finset (ZMod p)) :
    (∑ b : ZMod p, hits A T b * hits A T b) =
      ∑ u : ZMod p, hits A A u * hits T T u := by
  rw [hits_weighted A A (hits T T)]
  simp only [hits, card_filter, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, ← ite_and]
  rw [← card_filter, ← card_filter]
  apply card_bij' (fun b _ => a + b) (fun t _ => t - a)
  · intro b hb
    obtain ⟨_, hb, hz⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb, by rw [show a + b + (z - a) = z + b by abel]; exact hz⟩
  · intro t ht
    obtain ⟨ht, hz⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _, by rw [show a + (t - a) = t by abel]; exact ht,
      by rw [show z + (t - a) = t + (z - a) by abel]; exact hz⟩
  · intro b _
    abel
  · intro t _
    abel

end Ouyang
