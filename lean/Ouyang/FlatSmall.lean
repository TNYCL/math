module

public import Ouyang.LastWindow

/-! The remaining directions with three or four runs when the intersection is full. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {x s r n p : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

private theorem three_numerics (hx : 9 ≤ x) (h₃₃ : x ≤ 33) (hn : n ≤ x) (hr : r ≤ 3)
    (hshift : (4+s)*(x+s+2)+2+4*r ≤ r*(x+s+2)+5*(x+s)+4*n)
    (hpeak : ∀ u, s ≤ u → 2*((x-(1+u))*(x-u))+5*x ≤ x*x) :
    s ≤ 5 ∧ x ≤ 12 := by
  have ht : s*x+s*s+16 ≤ 8*x+2*s := by
    nlinarith only [hshift,hn,Nat.mul_le_mul_right (x+s-2) hr,
      congrArg (fun k => r*k) (Nat.sub_add_cancel (by omega : 2 ≤ x+s)),
      Nat.sub_add_cancel (by omega : 2 ≤ x+s)]
  have hs : s ≤ 6 := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right x hlarge]
  have hx' : x ≤ 15 := by
    have := hpeak 6 hs
    by_contra! hlt
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hlt
    rw [ha,show 16+a-(1+6)=9+a by omega,show 16+a-6=10+a by omega] at this
    nlinarith
  have hs' : s ≤ 5 := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right x hlarge]
  refine ⟨hs',?_⟩
  have := hpeak 5 hs'
  by_contra! hlt
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hlt
  rw [ha,show 13+a-(1+5)=7+a by omega,show 13+a-5=8+a by omega] at this
  nlinarith

private theorem at_least_fourteen (hx : 9 ≤ x) (hs : 2*s ≤ x)
    (h : 3*((x-(1+s))*(x-s))+5*x ≤ x*x) : 14 ≤ x := by
  have h₁ : x-2 ≤ 2*(x-(1+s)) := by omega
  have h₂ : x ≤ 2*(x-s) := by omega
  have h₃ := Nat.mul_le_mul h₁ h₂
  by_contra! hlt
  nlinarith only [h,h₃,hx,Nat.mul_le_mul_right x (show x ≤ 13 by omega),
    congrArg (fun t => t*x) (Nat.sub_add_cancel (by omega : 2 ≤ x))]

private theorem four_numerics (hx : 14 ≤ x) (h₃₃ : x ≤ 33) (hn : n ≤ x) (hr : r ≤ 4)
    (hshift : (4+s)*(x+s+2)+2+4*r ≤ r*(x+s+2)+5*(x+s)+4*n)
    (hpeak : ∀ u, s ≤ u → 3*((x-(1+u))*(x-u))+5*x ≤ x*x) : False := by
  have ht : s*x+s*s+18 ≤ 9*x+3*s := by
    nlinarith only [hshift,hn,Nat.mul_le_mul_right (x+s-2) hr,
      congrArg (fun k => r*k) (Nat.sub_add_cancel (by omega : 2 ≤ x+s)),
      Nat.sub_add_cancel (by omega : 2 ≤ x+s)]
  have hs : s ≤ 7 := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right x hlarge]
  have hx' : x ≤ 14 := by
    have := hpeak 7 hs
    by_contra! hlt
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hlt
    rw [ha,show 15+a-(1+7)=7+a by omega,show 15+a-7=8+a by omega] at this
    nlinarith
  have hs' : s ≤ 6 := by
    by_contra! hlarge
    nlinarith [Nat.mul_le_mul_right x hlarge]
  have := hpeak 6 hs'
  rw [show x=14 by omega] at this
  norm_num at this

/-- Exclude large primes when the smaller side has at most 33 elements. -/
theorem no_flat_small (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hbig : 49152 ≤ p) (hsmall : X.card ≤ 33) : False := by
  have hb := ho.2.1
  have hfull : X.card*(p-Y.card)+4 ≤ p := by
    have := Nat.mul_le_mul hsmall (show p-Y.card ≤ 62 by omega)
    omega
  have hpow : (2*B.card)^2 < p := by
    have := Nat.pow_le_pow_left (show 2*B.card ≤ 66 by omega) 2
    norm_num at this
    omega
  by_cases h₃ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 3
  · obtain ⟨d,hd,hr⟩ := h₃
    have hlo : 2 ≤ loss B B d := by
      by_contra! hh
      exact no_run_obstruction hp ho (Or.inr ⟨hd,by omega⟩)
    have hg : Expansion B 3 2 := by
      intro Q hq
      have := strong_growth hp ho (by omega) hq
      omega
    have hs := flat_shift (d := d) hp hn hx he h (by omega) hsmall (by omega)
    obtain ⟨hs',hx'⟩ := three_numerics (by omega) hsmall hx hr hs
      (fun _ hu => peak_gain hp hn hx hy he h hfull hg (by decide) hlo hu)
    exact no_order hp (by omega) hx he h (order_small hp hbig hb hx hx' hd hr hs')
  push Not at h₃
  obtain ⟨e,he₀,he'⟩ := half_shift hp (by omega) hx he h
  by_cases h₄ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 4
  · obtain ⟨d,hd,hr⟩ := h₄
    have hg : Expansion B 1 3 := PairGrowth.expand (t := 1)
      (growth_three hp hb (by omega) h₃ (Or.inl hpow))
    have := h₃ e he₀
    have h14 := at_least_fourteen (by omega) he' (peak_gain hp hn hx hy he h hfull hg
      (by decide) (show 3 ≤ loss B B e by omega) le_rfl)
    have hs := flat_shift (d := d) hp hn hx he h (by omega) hsmall (by omega)
    have : 3 ≤ loss B B d := by have := h₃ d hd; omega
    exact four_numerics h14 hsmall hx hr hs
      (fun _ hu => peak_gain hp hn hx hy he h hfull hg (by decide) this hu)
  push Not at h₄
  have hg : Expansion B 1 4 := PairGrowth.expand (t := 2)
    (growth_four hp hb (by omega) h₄ (Or.inl hpow))
  have := h₄ e he₀
  exact no_flat_four (by omega) he' (peak_gain hp hn hx hy he h hfull hg
    (by decide) (show 4 ≤ loss B B e by omega) le_rfl)

end Ouyang
