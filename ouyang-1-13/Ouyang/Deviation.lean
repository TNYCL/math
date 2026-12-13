module

public import Ouyang.Cubic

/-! Ortalamaları çıkartılmış korelasyonların sabit ve ikinci dereceden terimleri. -/
public section
namespace Ouyang
open Finset
variable {p : ℕ} [NeZero p] {X Y : Finset (ZMod p)}

theorem hits_sum_int (X Y : Finset (ZMod p)) :
    ∑ b, (hits X Y b : ℤ) = (X.card : ℤ)*Y.card := by
  exact_mod_cast hits_sum X Y

theorem sum_deviation (X Y : Finset (ZMod p)) :
    ∑ b, deviation X Y b = 0 := by
  unfold deviation
  rw [sum_sub_distrib,← mul_sum,hits_sum_int,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem deviation_energy (X Y : Finset (ZMod p)) :
    ∑ b, (deviation X Y b)^2 = ∑ u, deviation X X u * deviation Y Y u := by
  have h₁ (b) : deviation X Y b ^ 2 =
      (p : ℤ)^2*((hits X Y b : ℤ)*hits X Y b) -
      (2*p*(X.card : ℤ)*Y.card)*(hits X Y b : ℤ)+((X.card : ℤ)*Y.card)^2 := by
    unfold deviation;ring
  have h₂ (b) : deviation X X b*deviation Y Y b =
      (p : ℤ)^2*((hits X X b : ℤ)*hits Y Y b) -
      (p*(Y.card : ℤ)^2)*(hits X X b : ℤ) -
      (p*(X.card : ℤ)^2)*(hits Y Y b : ℤ)+((X.card : ℤ)*Y.card)^2 := by
    unfold deviation;ring
  have he : ∑ b, ((hits X Y b : ℤ)*hits X Y b) = ∑ b, ((hits X X b : ℤ)*hits Y Y b) := by
    exact_mod_cast hits_energy X Y
  simp_rw [h₁,h₂,sum_add_distrib,sum_sub_distrib,← mul_sum,hits_sum_int,he]
  ring

theorem deviation_variance (X Y : Finset (ZMod p)) :
    2*(∑ b, deviation X Y b ^ 2) ≤
      (∑ b, deviation X X b ^ 2)+(∑ b, deviation Y Y b ^ 2) := by
  rw [deviation_energy,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun b _ => by nlinarith only [sq_nonneg (deviation X X b - deviation Y Y b)]

theorem cubic_sum (X Y : Finset (ZMod p)) (w z : ℤ) :
    (∑ b, deviation X Y b ^ 3) +
      ∑ b, (w-deviation X Y b)*(deviation X Y b-z)^2 =
    (w+2*z)*(∑ b, deviation X Y b ^ 2)+p*w*z^2 := by
  have hh (d : ℤ) : d^3+(w-d)*(d-z)^2 =
      (w+2*z)*d^2-(2*w*z+z^2)*d+w*z^2 := by ring
  rw [← sum_add_distrib]
  simp_rw [hh]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_deviation,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem cube_cap {s : ℕ} (h : ∀ d : ZMod p, d ≠ 0 → s ≤ loss X X d) (z : ℤ) :
    let u := (X.card : ℤ)*(p-(X.card : ℤ))
    let a := u-(p : ℤ)*s
    (∑ b, deviation X X b ^ 3) ≤
      (a+2*z)*(∑ b, deviation X X b ^ 2)+p*(a*z^2+s*(u-z)^2) := by
  intro u a
  have hl (d) (hd : d ∈ univ.erase (0 : ZMod p)) :
      0 ≤ (a-deviation X X d)*(deviation X X d-z)^2 := by
    have hm := h d (mem_erase.mp hd).1
    have hi : (s : ℤ)+hits X X d ≤ X.card := by
      exact_mod_cast (show s+hits X X d ≤ X.card by have := hits_loss X X d;omega)
    refine mul_nonneg ?_ (sq_nonneg _)
    unfold a u deviation
    nlinarith only [mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg p)]
  have ht := sum_nonneg hl
  have he := cubic_sum X X a z
  have h₀ : deviation X X 0 = u := by unfold deviation u;rw [hits_zero];ring
  rw [← add_sum_erase _ (fun b => (a-deviation X X b)*(deviation X X b-z)^2)
    (mem_univ (0 : ZMod p)),h₀] at he
  have he' : a-u = -(p : ℤ)*s := by unfold a;ring
  rw [he'] at he
  nlinarith only [ht,he]

end Ouyang
