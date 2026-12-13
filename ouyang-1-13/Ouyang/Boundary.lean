module

public import Ouyang.Potential

/-! Bir kümenin iki öteleme yönünde ayrık fark alma işlemleri yer değiştirebilir. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {a b : ZMod p} {B : Finset (ZMod p)}
    {G : Type*} [AddCommGroup G]

/-- Yönlü sınır üzerinde bir fonksiyonun toplamı. -/
def flux (B : Finset (ZMod p)) (a : ZMod p) (F : ZMod p → G) :=
  (∑ z ∈ B \ shifted B a, F z) - ∑ z ∈ shifted B a \ B, F z

theorem flux_sum (B : Finset (ZMod p)) (a : ZMod p) (F : ZMod p → G) :
    flux B a F = ∑ z ∈ B, (F z - F (z+a)) := by
  rw [flux,sum_sdiff_sub_sum_sdiff,sum_sub_distrib,shifted,
    sum_image (show Set.InjOn (fun x => x+a) ↑B from fun _ _ _ _ he => add_right_cancel he)]

theorem flux_swap (B : Finset (ZMod p)) (a b : ZMod p) (F : ZMod p → G) :
    flux B a (fun z => F (z+b)-F z) = flux B b (fun z => F (z+a)-F z) := by
  rw [flux_sum,flux_sum]
  apply sum_congr rfl
  intro z _
  rw [show z+b+a=z+a+b by abel]
  abel

theorem flux_congr {F H : ZMod p → G}
    (h : ∀ z ∈ (B \ shifted B a) ∪ (shifted B a \ B), F z = H z) :
    flux B a F = flux B a H := by
  unfold flux
  rw [sum_congr rfl (show ∀ z ∈ B \ shifted B a, F z = H z from
      fun z hz => h z (mem_union_left _ hz)),
    sum_congr rfl (show ∀ z ∈ shifted B a \ B, F z = H z from
      fun z hz => h z (mem_union_right _ hz))]

omit [AddCommGroup G] in
private theorem rigid_height (F : ZMod p → ℤ)
    (h₁ : ∀ z ∈ B \ shifted B a, F z+1 ≤ F (z+b))
    (h₂ : ∀ z ∈ shifted B a \ B, F (z+b) ≤ F z+1)
    (h₃ : ∀ z ∈ B \ shifted B b, F (z+a) ≤ F z)
    (h₄ : ∀ z ∈ shifted B b \ B, F z ≤ F (z+a)) :
    (∀ z ∈ (B \ shifted B a) ∪ (shifted B a \ B), F (z+b)=F z+1) ∧
    (∀ z ∈ (B \ shifted B b) ∪ (shifted B b \ B), F (z+a)=F z) := by
  have he := flux_swap B a b F
  simp only [flux] at he
  have ha (z) (hz : z ∈ B \ shifted B a) : (1 : ℤ) ≤ F (z+b)-F z := by
    have := h₁ z hz
    omega
  have hb (z) (hz : z ∈ shifted B a \ B) : F (z+b)-F z ≤ (1 : ℤ) := by
    have := h₂ z hz
    omega
  have hc (z) (hz : z ∈ B \ shifted B b) : F (z+a)-F z ≤ (0 : ℤ) := by
    have := h₃ z hz
    omega
  have hd (z) (hz : z ∈ shifted B b \ B) : (0 : ℤ) ≤ F (z+a)-F z := by
    have := h₄ z hz
    omega
  have heq : (∑ _ ∈ B \ shifted B a, (1 : ℤ)) = ∑ _ ∈ shifted B a \ B, (1 : ℤ) := by
    rw [sum_const,sum_const,loss_reverse,loss]
  have hs₁ := sum_le_sum ha
  have hs₂ := sum_le_sum hb
  have hs₃ := sum_le_sum hc
  have hs₄ := sum_le_sum hd
  simp only [sum_const_zero] at hs₃ hs₄
  have h₁' := (sum_eq_sum_iff_of_le ha).mp (by omega)
  have h₂' := (sum_eq_sum_iff_of_le hb).mp (by omega)
  have h₃' := (sum_eq_sum_iff_of_le hc).mp (by simp only [sum_const_zero]; omega)
  have h₄' := (sum_eq_sum_iff_of_le hd).mp (by simp only [sum_const_zero]; omega)
  constructor
  · intro z hz
    rcases mem_union.mp hz with hu|hu
    · have := h₁' z hu
      omega
    · have := h₂' z hu
      omega
  · intro z hz
    rcases mem_union.mp hz with hu|hu
    · have := h₃' z hu
      omega
    · have := h₄' z hu
      omega

omit [AddCommGroup G] in
theorem boundary_height (h : FreeBox a b (loss B B b) (loss B B a)) :
    ∃ F : ZMod p → ℤ, (∀ z, 0 ≤ F z ∧ F z ≤ loss B B a) ∧
      (∀ z ∈ (B \ shifted B a) ∪ (shifted B a \ B), F (z+b)=F z+1) ∧
      (∀ z ∈ (B \ shifted B b) ∪ (shifted B b \ B), F (z+a)=F z) := by
  let P := shifted B b \ B
  let N := shifted (B \ shifted B b) a
  let R := B \ shifted B a
  let S := shifted (shifted B a \ B) b
  have hp : P.card ≤ loss B B b := le_rfl
  have hn : N.card ≤ loss B B b := by unfold N; rw [shifted_card,loss_reverse]
  have hr : R.card ≤ loss B B a := by unfold R; rw [loss_reverse]
  have hs : S.card ≤ loss B B a := by unfold S; rw [shifted_card]; exact le_rfl
  obtain ⟨F,hF,hstep⟩ := height_function h hp hn hr hs
  refine ⟨F,hF,rigid_height F ?_ ?_ ?_ ?_⟩
  · intro z hz
    simpa using hstep z 0 1 (by simp [CanStep,R,hz])
  · intro z hz
    have hm : z+b ∈ S := mem_image.mpr ⟨z,hz,rfl⟩
    have := hstep (z+b) 0 (-1) (by simp [CanStep,hm])
    simp at this
    omega
  · intro z hz
    have hm : z+a ∈ N := mem_image.mpr ⟨z,hz,rfl⟩
    simpa using hstep (z+a) (-1) 0 (by simp [CanStep,hm])
  · intro z hz
    simpa using hstep z 1 0 (by simp [CanStep,P,hz])

end Ouyang
