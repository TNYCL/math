module

public import Ouyang.Byte

/-! Üçlü korelasyon ile üçüncü momenti tamsayılar üzerinde karşılaştırıyoruz. -/
@[expose] public section
namespace Ouyang
open Finset
variable {p : ℕ} [NeZero p]

def corr (f g : ZMod p → ℤ) (u : ZMod p) : ℤ :=
  ∑ a : ZMod p, f a * g (a+u)

def tri (f : ZMod p → ℤ) (u v : ZMod p) : ℤ :=
  ∑ a : ZMod p, f a * f (a+u) * f (a+v)

theorem sum_translation (a : ZMod p) (f : ZMod p → ℤ) :
    ∑ u : ZMod p, f (a+u) = ∑ u : ZMod p, f u :=
  Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

theorem corr_cube (f g : ZMod p → ℤ) :
    ∑ b : ZMod p, (corr f g b)^3 = ∑ u : ZMod p, ∑ v : ZMod p, tri f u v * tri g u v := by
  have inner (a b : ZMod p) :
      ∑ u : ZMod p, f (a+u)*g (a+b+u) = corr f g b := by
    unfold corr
    rw [← sum_translation a (fun u => f u * g (u+b))]
    exact sum_congr rfl (fun u _ => by rw [show a+b+u=a+u+b by abel])
  have row (a : ZMod p) :
      ∑ t : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
        f a * f (a+u) * f (a+v) * (g t * g (t+u) * g (t+v)) =
      ∑ b : ZMod p, f a * g (a+b) * corr f g b * corr f g b := by
    rw [← sum_translation a]
    apply sum_congr rfl
    intro b _
    rw [← inner a b,mul_sum,sum_comm]
    apply sum_congr rfl
    intro u _
    rw [mul_sum,sum_mul]
    exact sum_congr rfl (fun v _ => by ring)
  rw [show (∑ b : ZMod p, corr f g b ^ 3) =
    ∑ a : ZMod p, ∑ b : ZMod p, f a * g (a+b) * corr f g b * corr f g b by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← sum_mul,← sum_mul]
      change corr f g b ^ 3 = corr f g b * corr f g b * corr f g b
      ring]
  simp_rw [← row,tri,sum_mul,mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ t : ZMod p,
    (∑ a : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
      f a * f (a+u) * f (a+v) * (g t * g (t+u) * g (t+v))) =
      ∑ u : ZMod p, ∑ v : ZMod p, ∑ a : ZMod p,
        f a * f (a+u) * f (a+v) * (g t * g (t+u) * g (t+v)) by
      intro t;rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

def indicatorZ (X : Finset (ZMod p)) (a : ZMod p) : ℤ := if a ∈ X then 1 else 0

def centered (X : Finset (ZMod p)) (a : ZMod p) : ℤ := p * indicatorZ X a - X.card

def deviation (X Y : Finset (ZMod p)) (b : ZMod p) : ℤ :=
  (p : ℤ) * (hits X Y b : ℤ) - (X.card : ℤ)*Y.card

theorem indicator_total (X : Finset (ZMod p)) : ∑ a, indicatorZ X a = (X.card : ℤ) := by
  simp [indicatorZ]

theorem indicator_hits (X Y : Finset (ZMod p)) (u : ZMod p) :
    ∑ a, indicatorZ X a * indicatorZ Y (a+u) = (hits X Y u : ℤ) := by
  simp only [indicatorZ,ite_mul,zero_mul,one_mul,← ite_and]
  rw [← sum_filter,sum_const]
  simp [hits]
  congr 1
  ext a
  simp

theorem centered_corr (X Y : Finset (ZMod p)) (u : ZMod p) :
    corr (centered X) (centered Y) u = p * deviation X Y u := by
  have step (a : ZMod p) :
      centered X a * centered Y (a+u) =
      (p : ℤ)^2 * (indicatorZ X a * indicatorZ Y (a+u)) -
      p * (Y.card : ℤ) * indicatorZ X a - p * (X.card : ℤ) * indicatorZ Y (a+u) +
      (X.card : ℤ)*Y.card := by unfold centered;ring
  have sh : ∑ a, indicatorZ Y (a+u) = (Y.card : ℤ) := by
    simp_rw [add_comm _ u]
    rw [sum_translation,indicator_total]
  simp_rw [corr,step]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
    indicator_hits,indicator_total,sh,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  unfold deviation
  ring

theorem cubic_identity (X Y : Finset (ZMod p)) :
    (p : ℤ)^3 * (∑ b, (deviation X Y b)^3) =
    ∑ u : ZMod p, ∑ v : ZMod p, tri (centered X) u v * tri (centered Y) u v := by
  rw [← corr_cube]
  simp_rw [centered_corr,mul_pow,← mul_sum]

theorem cubic_nonneg (X Y : Finset (ZMod p)) (i j : ℤ) :
    0 ≤ i^2*(∑ b, (deviation X X b)^3)+2*i*j*(∑ b, (deviation X Y b)^3)+
      j^2*(∑ b, (deviation Y Y b)^3) := by
  have hp : 0 < (p : ℤ)^3 := by have := NeZero.pos p; positivity
  apply nonneg_of_mul_nonneg_right _ hp
  rw [mul_add,mul_add,mul_left_comm _ (i^2),mul_left_comm _ (2*i*j),mul_left_comm _ (j^2),
    cubic_identity,cubic_identity,cubic_identity]
  simp_rw [mul_sum,← sum_add_distrib]
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  nlinarith only [sq_nonneg (i*tri (centered X) u v+j*tri (centered Y) u v)]

end Ouyang
