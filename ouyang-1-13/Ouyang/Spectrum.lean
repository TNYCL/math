module

public import Ouyang.Axes

/-! Sıfır dışındaki kayıpların dağılımı ve iki katmanı birleştiren sınır. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p i j a d e w : ℕ} [NeZero p] {X Y B : Finset (ZMod p)}

def off (p : ℕ) [NeZero p] : Finset (ZMod p) := univ.erase 0
def selfSize (X : Finset (ZMod p)) (i : ℕ) :=
  ((off p).filter fun u => loss X X u ≤ i).card
def crossSize (X Y : Finset (ZMod p)) (i : ℕ) := (below (hits X Y) i).card

@[simp] theorem mem_off {u : ZMod p} : u ∈ off p ↔ u ≠ 0 := by simp [off]
@[simp] theorem card_off (p : ℕ) [NeZero p] : (off p).card = p-1 := by
  simp [off,card_erase_of_mem,ZMod.card]

theorem loss_caps (X : Finset (ZMod p)) (u : ZMod p) :
    loss X X u ≤ min X.card (p-X.card) := by
  apply le_min
  · have := hits_loss X X u;omega
  have h : shifted X u \ X ⊆ Xᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  simpa only [loss,card_compl,ZMod.card] using card_le_card h

theorem selfSize_eq (X : Finset (ZMod p)) (i : ℕ) :
    (layer X X i).card = selfSize X i + 1 := by
  have h : (off p).filter (fun u => loss X X u ≤ i) = (layer X X i).erase 0 := by
    ext u;simp
  have hz : (0 : ZMod p) ∈ layer X X i := mem_layer.mpr (by rw [loss_zero];omega)
  rw [selfSize,h,card_erase_add_one hz]

theorem selfSize_mono (X : Finset (ZMod p)) (h : j ≤ i) : selfSize X j ≤ selfSize X i :=
  card_le_card (fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans h⟩)

theorem hits_off (X : Finset (ZMod p)) :
    ∑ u ∈ off p, hits X X u = X.card*(X.card-1) := by
  have h := hits_sum X X
  rw [← add_sum_erase _ (hits X X) (mem_univ 0),hits_zero] at h
  change (∑ u ∈ (univ : Finset (ZMod p)).erase 0, hits X X u) = _
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem loss_total (X : Finset (ZMod p)) :
    ∑ u ∈ off p, loss X X u = X.card*(p-X.card) := by
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun u _ => hits_loss X X u)
  rw [sum_add_distrib,hits_sum,sum_const,card_univ,ZMod.card,smul_eq_mul,
    ← add_sum_erase _ (loss X X) (mem_univ 0),loss_zero,zero_add] at hs
  unfold off
  rw [Nat.mul_sub,mul_comm X.card p]
  omega

theorem selfSize_mass (X : Finset (ZMod p)) (hij : j ≤ i) (_hi : i ≤ X.card) :
    (X.card-i)*(selfSize X i-selfSize X j)+(X.card-j)*selfSize X j ≤ X.card*(X.card-1) := by
  let F (t : ℕ) := (off p).filter fun u => loss X X u ≤ t
  have hsub : F j ⊆ F i := fun u hu => by
    have hu' := mem_filter.mp hu;exact mem_filter.mpr ⟨hu'.1,hu'.2.trans hij⟩
  have h (t) (U : Finset (ZMod p)) (hu : U ⊆ F t) :
      (X.card-t)*U.card ≤ ∑ u ∈ U, hits X X u := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun u hu' => by
      have := (mem_filter.mp (hu hu')).2
      have := hits_loss X X u
      omega
  have h₁ := h i (F i \ F j) sdiff_subset
  have h₂ := h j (F j) (Subset.refl _)
  have h₃ := sum_le_sum_of_subset_of_nonneg (filter_subset (fun u => loss X X u ≤ i) (off p))
    (f := hits X X) (fun _ _ _ => Nat.zero_le _)
  rw [card_sdiff_of_subset hsub] at h₁
  have hs := Nat.add_le_add h₁ h₂
  rw [sum_sdiff hsub] at hs
  rw [hits_off] at h₃
  exact hs.trans h₃

theorem selfSize_growth (hp : p.Prime) (X : Finset (ZMod p)) (i j : ℕ) :
    min (p-1) (selfSize X i+selfSize X j) ≤ selfSize X (i+j) := by
  have hne (t) : (layer X X t).Nonempty := ⟨0,mem_layer.mpr (by rw [loss_zero];omega)⟩
  have hsub : layer X X i + layer X X j ⊆ layer X X (i+j) := by
    intro a ha
    obtain ⟨v,hv,u,hu,rfl⟩ := mem_add.mp ha
    exact mem_layer.mpr ((self_loss_add X _ _).trans
      (Nat.add_le_add (mem_layer.mp hv) (mem_layer.mp hu)))
  have h := (ZMod.cauchy_davenport hp (hne i) (hne j)).trans (card_le_card hsub)
  simp_rw [selfSize_eq] at h
  omega

omit [NeZero p] in
theorem linear_cap {s t m : ℕ} (ha : 2 ≤ a) (hst : t ≤ s)
    (hm : min (p-1) (s+t) ≤ m) (hd : d ≤ w) (he : e ≤ w)
    (hs : (a-i)*(s-t)+(a-j)*t ≤ a*(a-1))
    (hd' : d*(a*(a-1)) ≤ w*(p-1)*(a-i))
    (he' : (d+e)*(a*(a-1)) ≤ w*(p-1)*(a-j)) :
    d*s+e*t ≤ w*m := by
  rcases min_le_iff.mp hm with h|h
  · apply le_of_mul_le_mul_right _ (show 0 < a*(a-1) by
      exact Nat.mul_pos (by omega) (by omega))
    calc
      _ = d*(a*(a-1))*(s-t)+(d+e)*(a*(a-1))*t := by
        nlinarith only [congrArg (fun v => d*(a*(a-1))*v) (Nat.sub_add_cancel hst)]
      _ ≤ w*(p-1)*(a-i)*(s-t)+w*(p-1)*(a-j)*t :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hd') (Nat.mul_le_mul_right _ he')
      _ = w*(p-1)*((a-i)*(s-t)+(a-j)*t) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) hs
  · exact (Nat.add_le_add (Nat.mul_le_mul_right s hd) (Nat.mul_le_mul_right t he)).trans
      (by rw [← Nat.mul_add];exact Nat.mul_le_mul_left _ h)

theorem linear_growth (hp : p.Prime) (X : Finset (ZMod p))
    (ha : 2 ≤ X.card) (hij : j ≤ i) (hi : i ≤ X.card)
    (hd : d ≤ w) (he : e ≤ w)
    (hd' : d*(X.card*(X.card-1)) ≤ w*(p-1)*(X.card-i))
    (he' : (d+e)*(X.card*(X.card-1)) ≤ w*(p-1)*(X.card-j)) :
    d*selfSize X i+e*selfSize X j ≤ w*selfSize X (i+j) :=
  linear_cap ha (selfSize_mono X hij) (selfSize_growth hp X i j) hd he
    (selfSize_mass X hij hi) hd' he'

end Ouyang
