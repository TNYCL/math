module

public import Ouyang.Boundary

/-! A short relation controlled by the product of the losses. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {a b : ZMod p} {B : Finset (ZMod p)}

theorem flux_area (hp : p.Prime) (hodd : 2 < p) (ha : a ≠ 0) (F : ZMod p → ℤ)
    (hv : ∀ z ∈ (B \ shifted B a) ∪ (shifted B a \ B), F (z+b)=F z+1)
    (hh : ∀ z ∈ (B \ shifted B b) ∪ (shifted B b \ B), F (z+a)=F z) :
    ((B.card : ℤ)+flux B b F : ℤ) % (p : ℤ) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let H (z : ZMod p) := 2*z*(F z : ZMod p)-b*(F z : ZMod p)*((F z : ZMod p)+1)
  have h₁ : flux B a (fun z => H (z+b)-H z) = flux B a (fun z => 2*z) := by
    apply flux_congr
    intro z hz
    unfold H
    rw [hv z hz,Int.cast_add,Int.cast_one]
    ring
  have h₂ : flux B b (fun z => H (z+a)-H z) =
      flux B b (fun z => 2*a*(F z : ZMod p)) := by
    apply flux_congr
    intro z hz
    unfold H
    rw [hh z hz]
    ring
  have h₃ : flux B a (fun z => 2*z) = -(2*a)*(B.card : ZMod p) := by
    rw [flux_sum]
    simp_rw [show ∀ z, 2*z-2*(z+a)= -(2*a) by intro z; ring]
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have h₄ : flux B b (fun z => 2*a*(F z : ZMod p)) = 2*a*((flux B b F : ℤ) : ZMod p) := by
    simp only [flux,Int.cast_sub,Int.cast_sum,mul_sub,mul_sum]
  have h₀ := flux_swap B a b H
  rw [h₁,h₂,h₃,h₄] at h₀
  have ht : (2 : ZMod p) ≠ 0 := by
    intro he
    have := congrArg ZMod.val he
    rw [ZMod.val_ofNat,Nat.mod_eq_of_lt hodd,ZMod.val_zero] at this
    omega
  apply Int.emod_eq_zero_of_dvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_add,Int.cast_natCast]
  apply mul_left_cancel₀ (mul_ne_zero ht ha)
  rw [mul_add,mul_zero,← h₀,neg_mul,add_neg_cancel]

theorem box_alternative (hp : p.Prime) (hodd : 2 < p) (ha : a ≠ 0)
    (h : FreeBox a b (loss B B b) (loss B B a)) :
    B.card ≤ loss B B b * loss B B a ∨ p ≤ B.card + loss B B b * loss B B a := by
  obtain ⟨F,hF,hv,hh⟩ := boundary_height h
  have h₀ := flux_area hp hodd ha F hv hh
  have hsum (U : Finset (ZMod p)) (hu : U.card = loss B B b) :
      0 ≤ ∑ z ∈ U, F z ∧ (∑ z ∈ U, F z) ≤ ((loss B B b * loss B B a : ℕ) : ℤ) := by
    refine ⟨sum_nonneg (fun z _ => (hF z).1),?_⟩
    simpa only [hu,nsmul_eq_mul,Int.natCast_mul] using
      sum_le_card_nsmul U F (loss B B a : ℤ) (fun z _ => (hF z).2)
  have hl := hsum (B \ shifted B b) (loss_reverse _ _)
  have hr := hsum (shifted B b \ B) rfl
  by_contra! hbad
  have hpos : 0 < (B.card : ℤ)+flux B b F := by unfold flux; omega
  have hsmall : (B.card : ℤ)+flux B b F < (p : ℤ) := by unfold flux; omega
  rw [Int.emod_eq_of_lt hpos.le hsmall] at h₀
  omega

/--
If the product of the losses of two translations is smaller than both the set and its
complement, the two steps satisfy a relation with small coefficients.
-/
theorem short_relation (hp : p.Prime) (hodd : 2 < p) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : loss B B b * loss B B a < B.card)
    (h₂ : B.card + loss B B b * loss B B a < p) :
    ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ i.natAbs ≤ loss B B b ∧ j.natAbs ≤ loss B B a ∧
      (i : ZMod p)*a = (j : ZMod p)*b := by
  let : Fact p.Prime := ⟨hp⟩
  have hno : ¬ FreeBox a b (loss B B b) (loss B B a) := by
    intro hh
    have := box_alternative hp hodd ha hh
    omega
  unfold FreeBox at hno
  push Not at hno
  obtain ⟨i,j,hi,hi',hj,hj',he,hne⟩ := hno
  have hi₀ : i ≠ 0 := by
    intro he₀
    have hz : (j : ZMod p)*b = 0 := by simpa [he₀] using he
    have := hne he₀
    have hle : loss B B a ≤ B.card := (card_le_card sdiff_subset).trans_eq (shifted_card _ _)
    exact this (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hz).resolve_right hb)) (by omega))
  have hj₀ : j ≠ 0 := by
    intro he₀
    have hz : (i : ZMod p)*a = 0 := by simpa [he₀] using he
    have hle : loss B B b ≤ B.card := (card_le_card sdiff_subset).trans_eq (shifted_card _ _)
    exact hi₀ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp hz).resolve_right ha)) (by omega))
  refine ⟨i,-j,hi₀,neg_ne_zero.mpr hj₀,by omega,by omega,?_⟩
  rw [Int.cast_neg,neg_mul]
  exact eq_neg_of_add_eq_zero_left he

end Ouyang
