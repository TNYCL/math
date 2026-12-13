module

public import Ouyang.HalfShift

/-! The weight contribution of shifts with full intersection. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p k q s : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

/-- A translate that misses the complement has full intersection. -/
theorem full_peaks [NeZero p] (X Y : Finset (ZMod p))
    (h : X.card*(p-Y.card)+4 ≤ p) :
    ∃ R : Finset (ZMod p), 4 ≤ R.card ∧ ∀ u ∈ R, hits X Y u = X.card := by
  refine ⟨(Yᶜ-X)ᶜ,?_,?_⟩
  · have hu : (Yᶜ-X).card ≤ Yᶜ.card*X.card := card_sub_le
    rw [card_compl,ZMod.card,mul_comm] at hu
    rw [card_compl,ZMod.card]
    omega
  intro u hu
  rw [hits,card_filter_eq_iff]
  intro a ha
  by_contra hbad
  exact (mem_compl.mp hu) (mem_sub.mpr ⟨a+u,mem_compl.mpr hbad,a,ha,add_sub_cancel_left _ _⟩)

theorem peak_gain (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hfull : X.card*(p-Y.card)+4 ≤ p) (hg : Expansion B q k) (hq : q ≤ 3)
    (hk : k ≤ loss B B d) (hs : loss X X d ≤ s) :
    k*((X.card-(1+s))*(X.card-s))+5*X.card ≤ X.card*X.card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨R,hr,hr'⟩ := full_peaks X Y hfull
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
  let P := shifted B d \ B
  have hp₁ : k ≤ P.card := hk
  have hp₂ : P ⊆ Bᶜ := fun _ hu => mem_compl.mpr (mem_sdiff.mp hu).2
  have hp₃ (u) (hu : u ∈ P) : hits X Y u ≤ 1+s := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    exact (hits_shift X Y v d).1.trans (Nat.add_le_add (h v hv) hs)
  have hr₂ : R ⊆ Bᶜ := by
    intro u hu
    apply mem_compl.mpr
    intro hm
    have : hits X Y u ≤ 1 := h u hm
    rw [hr' u hu] at this
    omega
  have hm := bonus_bound hp (by omega) (card_pos.mp (by omega)) hx hy he h
    (by omega : 1 < X.card) ⟨z,hr' z hz⟩ (hits_le X Y) hg P R hp₁ hp₂ hp₃
    (by omega) hr₂ (fun u hu => (hr' u hu).ge)
  rw [weight,weight,Nat.sub_self,zero_mul,Nat.sub_zero,
    show X.card+1-(1+s)=X.card-s by omega] at hm
  have := Nat.mul_le_mul_right X.card hx
  omega

private theorem large_flat {x : ℕ} (hx : 34 ≤ x)
    (h : 2*((x-(1+11))*(x-11))+5*x ≤ x*x) : False := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hx
  rw [hv,show 34+v-(1+11)=22+v by omega,show 34+v-11=23+v by omega] at h
  nlinarith

private theorem medium_flat {x : ℕ} (hx : 34 ≤ x)
    (h : 3*((x-(1+13))*(x-13))+5*x ≤ x*x) : False := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hx
  rw [hv,show 34+v-(1+13)=20+v by omega,show 34+v-13=21+v by omega] at h
  nlinarith

theorem no_flat_four {x s : ℕ} (hx : 9 ≤ x) (hs : 2*s ≤ x)
    (h : 4*((x-(1+s))*(x-s))+5*x ≤ x*x) : False := by
  have hm := Nat.mul_le_mul (show x-2 ≤ 2*(x-(1+s)) by omega) (show x ≤ 2*(x-s) by omega)
  nlinarith only [hx,h,hm,congrArg (fun v => v*x) (Nat.sub_add_cancel (by omega : 2 ≤ x))]

theorem flat_side (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hfull : X.card*(p-Y.card)+4 ≤ p) : X.card ≤ 33 := by
  have hb := ho.2.1
  by_contra! hlt
  by_cases h₅ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 5
  · obtain ⟨d,hd,hl⟩ := h₅
    have hlo : 2 ≤ loss B B d := by
      by_contra! hh
      exact no_run_obstruction hp ho (Or.inr ⟨hd,by omega⟩)
    have hg : Expansion B 3 2 := by
      intro Q hq
      have := strong_growth hp ho (by omega) hq
      omega
    have := shift_control hp hx (by omega) (by omega) h d (by omega)
    exact large_flat hlt (peak_gain hp hn hx hy he h hfull hg (by decide) hlo (by omega))
  push Not at h₅
  by_cases h₇ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 7
  · obtain ⟨d,hd,hl⟩ := h₇
    have hg : Expansion B 1 3 := by
      intro Q hq
      have := growth_of_no_direction (Q := Q) (t := 1) hp hb (by omega) h₅
      omega
    have := shift_control hp hx (by omega) (by omega) h d (by omega)
    have := h₅ d hd
    exact medium_flat hlt (peak_gain hp hn hx hy he h hfull hg (by decide)
      (show 3 ≤ loss B B d by omega) (by omega))
  push Not at h₇
  have hg : Expansion B 1 4 := by
    intro Q hq
    have := growth_of_no_direction (Q := Q) (t := 2) hp hb (by omega) h₇
    omega
  obtain ⟨d,hd,hs⟩ := half_shift hp (by omega) hx he h
  have := h₇ d hd
  exact no_flat_four (by omega) hs (peak_gain hp hn hx hy he h hfull hg (by decide)
    (show 4 ≤ loss B B d by omega) le_rfl)

end Ouyang
