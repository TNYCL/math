module

public import Ouyang.ExactMoment

/-! Two complementary inequalities restricting the direction for large primes. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {x n r s D p : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

theorem dense_three_impossible (hn : 9 ≤ n) (hx : n ≤ x) (hd : D+4=x+n) (hs : 2*s ≤ x)
    (hm : 3*((x-(1+s))*(D-s))+D*(x+5) ≤ D*(2*n)) : False := by
  have hh := Nat.mul_le_mul (show x-2 ≤ 2*(x-(1+s)) by omega)
    (show 2*D-x ≤ 2*(D-s) by omega)
  have ht : 2*D*(x+4)+8*D*(x-n) ≤ 3*x*(x-2) := by
    nlinarith only [hm,hh,congrArg (fun t => t*(x-2)) (show 2*D-x+x=2*D by omega),
      congrArg (fun t => D*t) (show x-2+2=x by omega),
      congrArg (fun t => D*t) (show x-n+n=x by omega)]
  have he := Nat.mul_le_mul_right (x-n) (show x+4 ≤ 4*D by omega)
  nlinarith only [ht,he,congrArg (fun t => t*(x+4)) (show D+(x-n)+4=2*x by omega),
    congrArg (fun t => x*t) (show x-2+2=x by omega),Nat.mul_le_mul_right x (show 9 ≤ x by omega),
    show 9 ≤ x by omega]

theorem dense_two_numeric (hn : 9 ≤ n) (hx : n ≤ x) (hd : D+4=x+n) (hs : 1+s ≤ x)
    (hm : 2*((x-(1+s))*(D-s))+D*(x+5) ≤ D*(2*n)) :
    (2*x-4)*(x+3)+2*s*(1+s) ≤ (2*x-4)*(2*s)+2*s*x := by
  have e₁ : x-(1+s)+1+s=x := by omega
  have e₂ : D-s+s=D := by omega
  have e₃ : D+(x-n)=2*x-4 := by omega
  have hv := Nat.mul_le_mul_right (x-n) (show x+3 ≤ 2*D+2*s by omega)
  nlinarith only [hm,hv,congrArg (fun t => t*(x+3)) e₃,
    congrArg (fun t => t*(2*s)) e₃,congrArg (fun t => t*D) (show x-n+n=x by omega),
    congrArg (fun t => t*(x-(1+s))) e₂,congrArg (fun t => t*s) e₁,congrArg (fun t => t*D) e₁]

private theorem dense_two_limit (hx : 9 ≤ x) (hn : n ≤ x) (hr : r ≤ 3)
    (hshift : (4+s)*(x+s+2)+2+4*r ≤ r*(x+s+2)+5*(x+s)+4*n)
    (hlim : ∀ u, s ≤ u → u+1 ≤ x →
      (2*x-4)*(x+3)+2*u*(1+u) ≤ (2*x-4)*(2*u)+2*u*x) : x = 9 := by
  have ht : s*x+s*s+16 ≤ 8*x+2*s := by
    nlinarith only [hshift,hn,Nat.mul_le_mul_right (x+s-2) hr,
      congrArg (fun k => r*k) (Nat.sub_add_cancel (by omega : 2 ≤ x+s)),
      Nat.sub_add_cancel (by omega : 2 ≤ x+s)]
  have hs : s ≤ 7 := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right x hlarge]
  have he := show 2*x-4+4=2*x by omega
  have he' := congrArg (fun t => t*x) he
  have hx' : x ≤ 14 := by
    have := hlim 7 hs (by omega)
    by_contra! hlt
    nlinarith only [he,he',this,hlt,Nat.mul_le_mul_right x (show 15 ≤ x by omega)]
  have hs' : s ≤ 5 := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right x hlarge]
  have := hlim 5 hs' (by omega)
  by_contra! hlt
  nlinarith only [he,he',this,show 10 ≤ x by omega,Nat.mul_le_mul_right x (show 10 ≤ x by omega)]

theorem quadratic_side (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hbig : 81 ≤ p) :
    X.card + (p+1-B.card-5)*2 ≤ X.card * X.card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hroom
  have hD : Yᶜ.card+4=X.card+B.card := by rw [card_compl,ZMod.card];omega
  obtain ⟨e,he₀,he'⟩ := half_shift hp (by omega) hx he h
  by_cases h₃ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 3
  · obtain ⟨d,hd,hr⟩ := h₃
    have hlo (u : ZMod p) (hu : u ≠ 0) : 2 ≤ loss B B u := by
      by_contra! hh
      exact no_run_obstruction hp ho (Or.inr ⟨hu,by omega⟩)
    have hg : Expansion B 3 2 := by
      intro Q hq
      have := strong_growth hp ho (by omega) hq
      omega
    have step (u : ZMod p) (hu : u ≠ 0) (s : ℕ) (hs : loss X X u ≤ s) (hs' : s+1 ≤ X.card) :=
      dense_two_numeric hn hx hD (by omega : 1+s ≤ X.card)
        (dense_direction hp hn hx he h hg (hlo u hu) hs (by omega) (by omega))
    have hs := shift_control hp hx (by omega) (by omega) h d (by omega)
    have hsmall : X.card ≤ 20 := by
      by_contra! hlt
      have hh := step d hd 9 (by omega) (by omega)
      have hc : 2*X.card-4+4=2*X.card := by omega
      nlinarith only [hh,hc,congrArg (fun t => t*X.card) hc,hlt,
        Nat.mul_le_mul_right X.card (show 21 ≤ X.card by omega)]
    have hm := wide_shift (d := d) hp hn hx he h (by omega) (by omega)
    have hx' := dense_two_limit (by omega) hx hr hm (step d hd)
    have hh := step e he₀ 4 (by omega) (by omega)
    rw [hx'] at hh
    norm_num at hh
  push Not at h₃
  have hg := exact_three hp ho.2.1 (by omega) h₃
  have := h₃ _ he₀
  exact dense_three_impossible hn hx hD he' (dense_direction hp hn hx he h
    hg.expand (show 3 ≤ loss B B e by omega) le_rfl (by omega) (by omega))

theorem quadratic_obstruction (hp : p.Prime) (ho : Obstruction A B T) (hbig : 81 ≤ p) :
    min A.card T.card + (p+1-B.card-5)*2 ≤ min A.card T.card * min A.card T.card := by
  have ⟨hn,hx,_⟩ := ninety_six_obstruction hp ho
  have ⟨_,_,_,_,he,h⟩ := ho
  rcases le_total A.card T.card with ht|ht
  · rw [min_eq_left ht]
    exact quadratic_side hp ho hn (by omega) ht (by omega) h hbig
  · rw [min_eq_right ht]
    have hl := quadratic_side hp ho hn (by rw [card_neg];omega)
      (by rw [card_neg,card_neg];omega) (by rw [card_neg,card_neg];omega) (avoids_dual h) hbig
    rw [card_neg] at hl
    exact hl

theorem quadratic_prime (hp : p.Prime) (ho : Obstruction A B T) : p ≤ 2020 := by
  by_contra! hbig
  have ⟨hn,hx,hu⟩ := ninety_six_obstruction hp ho
  have hq := quadratic_obstruction hp ho (by omega)
  have ⟨_,_,_,_,he,h⟩ := ho
  have hsmall : min A.card T.card ≤ 63 := by
    rcases le_total A.card T.card with ht|ht
    · have := split_limit hp ho hn (by omega) ht (by omega) h
      omega
    · have hl := split_limit hp ho hn (by rw [card_neg];omega) (by rw [card_neg,card_neg];omega)
        (by rw [card_neg,card_neg]; omega) (avoids_dual h)
      rw [card_neg] at hl
      omega
  have := Nat.mul_le_mul_right (min A.card T.card) hsmall
  omega

end Ouyang
