module

public import Ouyang.Deviation

/-! A cubic bound that separates many small intersections from a few large ones. -/
@[expose] public section
namespace Ouyang
open Finset
variable {p s t : ℕ} [NeZero p] {X Y B R : Finset (ZMod p)} {l z w h : ℤ}

private theorem cap_point {a : ℤ} (hl : l ≤ z) (hl' : l ≤ w) (hz : 2*z ≤ w+h)
    (hw : w ≤ h) (ha : a ≤ h) (b e : Prop) [Decidable b] [Decidable e]
    (hb : b → a ≤ l) (he : w < a → e) :
    (if b then (w-l)*(l-z)^2 else 0) ≤
      (w-a)*(a-z)^2+(if e then (h-w)*(h-z)^2 else 0) := by
  have hp : 0 ≤ (h-w)*(h-z)^2 := mul_nonneg (by omega) (sq_nonneg _)
  by_cases hb' : b
  · have := hb hb'
    have hu : (w-l)*(l-z)^2 ≤ (w-a)*(a-z)^2 :=
      mul_le_mul (by omega) (by nlinarith) (sq_nonneg _) (by omega)
    split_ifs <;> omega
  rw [ite_eq_right hb']
  by_cases hsmall : a ≤ w
  · have := mul_nonneg (show 0 ≤ w-a by omega) (sq_nonneg (a-z))
    split <;> omega
  rw [ite_eq_left (he (by omega))]
  have hu : (a-w)*(a-z)^2 ≤ (h-w)*(h-z)^2 :=
    mul_le_mul (by omega) (by nlinarith) (sq_nonneg _) (by omega)
  nlinarith only [hu]

theorem cube_cross (hl : l ≤ z) (hl' : l ≤ w) (hz : 2*z ≤ w+h) (hw : w ≤ h)
    (hmax : ∀ u, deviation X Y u ≤ h)
    (hb : ∀ b ∈ B, deviation X Y b ≤ l) (hr : ∀ u, w < deviation X Y u → u ∈ R) :
    (∑ b, deviation X Y b ^ 3)+B.card*((w-l)*(l-z)^2) ≤
    (w+2*z)*(∑ b, deviation X Y b ^ 2)+p*w*z^2+R.card*((h-w)*(h-z)^2) := by
  have ht := sum_le_sum (s := univ) (fun b _ =>
    cap_point hl hl' hz hw (hmax b) (b ∈ B) (b ∈ R) (hb b) (hr b))
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    univ_inter,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  have he := cubic_sum X Y w z
  omega

def apex (p x : ℕ) := (x : ℤ)*((p : ℤ)-x)
def upperTerm (p x s : ℕ) (z : ℤ) :=
  let u := apex p x
  (u-(p : ℤ)*s)*z^2 + s*(u-z)^2

theorem cubic_bound (hs : ∀ d : ZMod p, d ≠ 0 → s ≤ loss X X d)
    (ht : ∀ d : ZMod p, d ≠ 0 → t ≤ loss Y Y d)
    (hl : l ≤ z) (hl' : l ≤ w) (hz : 2*z ≤ w+h) (hw : w ≤ h)
    (hmax : ∀ u, deviation X Y u ≤ h)
    (hb : ∀ b ∈ B, deviation X Y b ≤ l) (hr : ∀ u, w < deviation X Y u → u ∈ R)
    (a e : ℤ) (hk : 0 ≤ w+2*z)
    (ha : apex p X.card-(p : ℤ)*s+2*a ≤ -(w+2*z))
    (he : apex p Y.card-(p : ℤ)*t+2*e ≤ -(w+2*z)) :
    2*B.card*((w-l)*(l-z)^2) ≤
      p*(upperTerm p X.card s a+upperTerm p Y.card t e+2*w*z^2)+
      2*R.card*((h-w)*(h-z)^2) := by
  have h₁ := cube_cap hs a
  have h₂ := cube_cap ht e
  change (∑ b, deviation X X b ^ 3) ≤
    (apex p X.card-(p : ℤ)*s+2*a)*(∑ b, deviation X X b ^ 2)+p*upperTerm p X.card s a at h₁
  change (∑ b, deviation Y Y b ^ 3) ≤
    (apex p Y.card-(p : ℤ)*t+2*e)*(∑ b, deviation Y Y b ^ 2)+p*upperTerm p Y.card t e at h₂
  have h₃ := cube_cross hl hl' hz hw hmax hb hr
  have hm := mul_le_mul_of_nonneg_left (deviation_variance X Y) hk
  have huh := mul_le_mul_of_nonneg_right ha
    (sum_nonneg (s := univ) (fun u _ => sq_nonneg (deviation X X u)))
  have hvh := mul_le_mul_of_nonneg_right he
    (sum_nonneg (s := univ) (fun u _ => sq_nonneg (deviation Y Y u)))
  nlinarith only [h₁,h₂,h₃,hm,huh,hvh,cubic_nonneg X Y 1 1]

end Ouyang
