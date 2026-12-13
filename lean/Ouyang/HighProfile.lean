module

public import Ouyang.PrimeLimit

/-!
At least four points near a maximum when the prime exceeds sixteen times the smaller size.
-/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p q k s b c x : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

theorem four_high [NeZero p] (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card=p+4) (hlarge : 16*X.card ≤ p)
    (hcut : 8*b ≤ 7*X.card+7) (hy : 1 ≤ X.card) : 4 ≤ (atLeast X Y b).card := by
  let R := atLeast X Y b
  change 4 ≤ R.card
  by_contra! hlt
  have h₁ : (∑ u ∈ R, 8*hits X Y u) ≤ R.card*(8*X.card) := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := R) (g := fun _ => 8*X.card)
      (fun u _ => Nat.mul_le_mul_left 8 (hits_le X Y u))
  have h₂ : (∑ u ∈ Rᶜ, 8*hits X Y u) ≤ Rᶜ.card*(7*X.card) := by
    have hstep (u) (hu : u ∈ Rᶜ) : 8*hits X Y u ≤ 7*X.card := by
      have : hits X Y u < b := lt_of_not_ge fun h => mem_compl.mp hu (mem_atLeast.mpr h)
      omega
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := Rᶜ) hstep
  have htotal : (∑ z : ZMod p, 8*hits X Y z) = 8*(X.card*Y.card) := by rw [← mul_sum,hits_sum]
  rw [← sum_add_sum_compl R] at htotal
  have hc : Rᶜ.card+R.card=p := by rw [card_compl_add_card,ZMod.card]
  have h₃ : 8*Y.card > 7*p+R.card := by omega
  nlinarith only [h₁,h₂,htotal,Nat.mul_lt_mul_of_pos_left h₃ hy,
    congrArg (fun r => r*(7*X.card)) hc]

theorem high_gap (hx : c ≤ x) (hbc : b ≤ c) (hs : 1+s ≤ b) :
    (b-(1+s))*(x-s) ≤ weight 1 c x (1+s)-weight 1 c x b := by
  unfold weight
  rw [show x+1-(1+s) = x-s by omega,show c-(1+s) = c-b+(b-(1+s)) by omega,Nat.add_mul]
  have := Nat.mul_le_mul_left (c-b) (show x+1-b ≤ x-s by omega)
  omega

theorem high_gain (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hbig : 16*X.card ≤ p) (hg : Expansion B q k) (hq : q ≤ 3)
    (hd : k ≤ loss B B d) (hs : loss X X d ≤ s) (hb : 8*b ≤ 7*X.card+7)
    (hsb : 1+s ≤ b) (hb₂ : 2 ≤ b) :
    k*((b-(1+s))*(X.card-s)) < X.card*X.card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let c := hits X Y z
  have hmax (u) : hits X Y u ≤ c := hz _ (mem_univ _)
  have hcx : c ≤ X.card := hits_le _ _ _
  let R := atLeast X Y b
  have hr : 4 ≤ R.card := four_high hx he hbig hb (by omega)
  have hr' (v) (hv : v ∈ R) : b ≤ hits X Y v := mem_atLeast.mp hv
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < R.card by omega)
  have hbc := (hr' u hu).trans (hmax u)
  let P := shifted B d \ B
  have hp₁ : k ≤ P.card := hd
  have hp₂ : P ⊆ Bᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hp₃ (v) (hv : v ∈ P) : hits X Y v ≤ 1+s := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    exact (hits_shift X Y w d).1.trans (Nat.add_le_add (h w hw) hs)
  have hr₂ : R ⊆ Bᶜ := by
    intro v hv
    refine mem_compl.mpr fun hmem => ?_
    have h₁ : hits X Y v ≤ 1 := h v hmem
    have := hr' v hv
    omega
  have hm := bonus_bound hp (by omega) (card_pos.mp (by omega)) hx hy he h
    (by omega : 1 < c) ⟨z,rfl⟩ hmax hg P R hp₁ hp₂ hp₃
    (by omega) hr₂ hr'
  have := Nat.mul_le_mul_right X.card hx
  have := Nat.mul_le_mul_left k (high_gap hcx hbc hsb)
  omega

private theorem high_five (hx : 64 ≤ x) (hb : 7*x ≤ 8*b)
    (h : 2*((b-(1+11))*(x-11)) < x*x) : False := by
  have h₁ : 44*x ≤ 64*(b-(1+11)) := by omega
  have h₂ : 53*x ≤ 64*(x-11) := by omega
  nlinarith only [h,Nat.mul_le_mul h₁ h₂]

private theorem high_fifteen (hx : 64 ≤ x) (hb : 7*x ≤ 8*b)
    (h : 3*((b-(1+21))*(x-21)) < x*x) : False := by
  have h₁ : 34*x ≤ 64*(b-(1+21)) := by omega
  have h₂ : 43*x ≤ 64*(x-21) := by omega
  nlinarith only [h,Nat.mul_le_mul h₁ h₂]

private theorem high_many (hx : 64 ≤ x) (hb : 7*x ≤ 8*b) (hs : 2*s ≤ x)
    (h : 8*((b-(1+s))*(x-s)) < x*x) : False := by
  have h₁ : x ≤ 4*(b-(1+s)) := by omega
  have h₂ : x ≤ 2*(x-s) := by omega
  nlinarith only [h,Nat.mul_le_mul h₁ h₂]

theorem proportional_limit (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) (hlarge : 64 ≤ X.card) :
    p < 16*X.card := by
  by_contra! hbig
  let : NeZero p := ⟨hp.ne_zero⟩
  have hb := ho.2.1
  have hlin := linear_side hp (by omega) hx hy he h
  let b := (7*X.card+7)/8
  have h₁ : 7*X.card ≤ 8*b := by unfold b; omega
  have h₂ : 8*b ≤ 7*X.card+7 := by unfold b; omega
  by_cases h₅ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 5
  · obtain ⟨d,hd,hd'⟩ := h₅
    have hlo : 2 ≤ loss B B d := by
      by_contra! hh
      exact no_run_obstruction hp ho (Or.inr ⟨hd,by omega⟩)
    have hg : Expansion B 3 2 := by
      intro Q hq
      have := strong_growth hp ho (by omega) hq
      omega
    have hs := shift_control hp hx (by omega) (by omega) h d (by omega)
    exact high_five hlarge h₁ (high_gain hp hn hx hy he h hbig hg (by decide) hlo
      (by omega) h₂ (by omega) (by omega))
  push Not at h₅
  by_cases h₁₅ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 15
  · obtain ⟨d,hd,hd'⟩ := h₁₅
    have hg : Expansion B 1 3 := by
      intro Q hq
      have := growth_of_no_direction hp hb (Q := Q) (t := 1) (by omega)
        (fun v hv => h₅ v hv)
      omega
    have hs := shift_control hp hx (by omega) (by omega) h d (by omega)
    have := h₅ d hd
    exact high_fifteen hlarge h₁ (high_gain hp hn hx hy he h hbig hg (by decide)
      (show 3 ≤ loss B B d by omega) (by omega) h₂ (by omega) (by omega))
  push Not at h₁₅
  have hg : Expansion B 1 8 := by
    intro Q hq
    have := growth_of_no_direction hp hb (Q := Q) (t := 6) (by omega)
      (fun v hv => h₁₅ v hv)
    omega
  obtain ⟨d,hd,hs⟩ := half_shift hp (by omega) hx he h
  have := h₁₅ d hd
  exact high_many hlarge h₁ hs (high_gain hp hn hx hy he h hbig hg (by decide)
    (show 8 ≤ loss B B d by omega) le_rfl h₂ (by omega) (by omega))

end Ouyang
