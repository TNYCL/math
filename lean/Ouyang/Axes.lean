module

public import Ouyang.CubicBound

/-! Separate the terms in the triple correlation with two equal indices. -/
@[expose] public section
namespace Ouyang
open Finset
variable {p : ℕ} [NeZero p]

def variance (X Y : Finset (ZMod p)) : ℤ := ∑ b, deviation X Y b ^ 2
def third (X Y : Finset (ZMod p)) : ℤ := ∑ b, deviation X Y b ^ 3

theorem weighted_variance (X Y : Finset (ZMod p)) (i j : ℤ) :
    2*i*j*variance X Y ≤ i^2*variance X X + j^2*variance Y Y := by
  unfold variance
  rw [deviation_energy,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun b _ => by
    nlinarith only [sq_nonneg (i*deviation X X b - j*deviation Y Y b)]

theorem centered_total (X : Finset (ZMod p)) : ∑ a, centered X a = 0 := by
  unfold centered
  rw [sum_sub_distrib,← mul_sum,indicator_total,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

omit [NeZero p] in
theorem centered_sq (X : Finset (ZMod p)) (a : ZMod p) :
    centered X a * centered X a =
      ((p : ℤ)-2*X.card)*centered X a + apex p X.card := by
  unfold centered indicatorZ apex
  split <;> ring

theorem tri_first (X : Finset (ZMod p)) (d : ZMod p) :
    tri (centered X) 0 d = (p : ℤ)*((p : ℤ)-2*X.card)*deviation X X d := by
  have hs : ∑ a, centered X (a+d) = 0 := by
    simp_rw [add_comm _ d]
    rw [sum_translation,centered_total]
  unfold tri
  simp_rw [add_zero,centered_sq,add_mul,mul_assoc]
  rw [sum_add_distrib,← mul_sum,← mul_sum,hs]
  change ((p : ℤ)-2*X.card)*corr (centered X) (centered X) d + apex p X.card*0 = _
  rw [centered_corr]
  ring

theorem tri_second (f : ZMod p → ℤ) (d : ZMod p) : tri f d 0 = tri f 0 d :=
  sum_congr rfl fun _ _ => by ring

theorem tri_diag (f : ZMod p → ℤ) (d : ZMod p) : tri f d d = tri f 0 (-d) := by
  unfold tri
  rw [← sum_translation (-d)]
  apply sum_congr rfl
  intro a _
  rw [show -d+a+d=a by abel,show -d+a=a+ -d by abel,add_zero]
  ring

theorem axes_lower (f : ZMod p → ZMod p → ℤ)
    (hs : ∀ d, f d 0 = f 0 d) (hd : ∀ d, f d d = f 0 (-d)) :
    3*(∑ d, f 0 d ^ 2) ≤ (∑ u, ∑ v, f u v ^ 2)+2*f 0 0 ^ 2 := by
  have hv : (∑ u, f 0 (-u) ^ 2) = ∑ u, f 0 u ^ 2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have h (u : ZMod p) :
      f 0 u ^ 2 + f 0 (-u) ^ 2 + (if u=0 then (∑ d, f 0 d ^ 2) else 0) ≤
        (∑ v, f u v ^ 2) + (if u=0 then 2*f 0 0 ^ 2 else 0) := by
    by_cases hu : u = 0
    · simp [hu];ring_nf;exact le_rfl
    simp only [hu,↓reduceIte,add_zero]
    rw [← hd u,← hs u]
    have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ({0,u} : Finset (ZMod p)))
      (f := fun v => f u v ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [sum_pair (Ne.symm hu)] at hsub
    exact hsub
  have hm := sum_le_sum (s := univ) (fun u _ => h u)
  rw [sum_add_distrib,sum_add_distrib,hv,sum_add_distrib] at hm
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at hm
  linarith only [hm]

theorem axis_moment (X Y : Finset (ZMod p)) (i j : ℤ) :
    let a := i*((p : ℤ)-2*X.card)
    let e := j*((p : ℤ)-2*Y.card)
    3*(a^2*variance X X+2*a*e*variance X Y+e^2*variance Y Y) ≤
      (p : ℤ)*(i^2*third X X+2*i*j*third X Y+j^2*third Y Y) +
      2*(a*apex p X.card + e*apex p Y.card)^2 := by
  intro a e
  let f (u v) := i*tri (centered X) u v+j*tri (centered Y) u v
  have h := axes_lower f (fun d => by simp only [f,tri_second])
    (fun d => by simp only [f,tri_diag])
  have hv (d : ZMod p) :
      f 0 d ^ 2 = (p : ℤ)^2*(a^2*deviation X X d ^ 2 +
        2*a*e*(deviation X X d*deviation Y Y d) + e^2*deviation Y Y d ^ 2) := by
    simp only [f,tri_first,a,e];ring
  have hvs : (∑ d, f 0 d ^ 2) =
      (p : ℤ)^2*(a^2*variance X X + 2*a*e*variance X Y+e^2*variance Y Y) := by
    unfold variance
    simp_rw [hv]
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,deviation_energy X Y]
  have hz : f 0 0 = (p : ℤ)*(a*apex p X.card + e*apex p Y.card) := by
    simp only [f,tri_first,deviation,hits_zero,apex,a,e]
    ring
  have hsum : (∑ u, ∑ v, f u v ^ 2) =
      (p : ℤ)^3*(i^2*third X X+2*i*j*third X Y+j^2*third Y Y) := by
    unfold third
    rw [mul_add,mul_add,mul_left_comm _ (i^2),mul_left_comm _ (2*i*j),mul_left_comm _ (j^2),
      cubic_identity,cubic_identity,cubic_identity]
    simp_rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    unfold f;ring
  rw [hvs,hz,hsum] at h
  have hp : 0 < (p : ℤ)^2 := by have := NeZero.pos p; positivity
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h]

end Ouyang
