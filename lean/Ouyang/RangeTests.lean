module

public import Ouyang.HighPair

/-!
Two lower bounds on the mean, a linear upper bound and an endpoint test that can exclude all
small losses at once.
-/
@[expose] public section
namespace Ouyang
open Finset

variable {p x y n s b c k q u r d l v : ℕ}

def lowerQuotient (total sub d : ℕ) := (total-sub+(d-1))/d

theorem lower_quotient_le (h : x ≤ y+d*v) : lowerQuotient x y d ≤ v := by
  unfold lowerQuotient
  by_cases hd : d=0
  · simp [hd]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d),Nat.succ_mul,mul_comm v d]
  omega

theorem linear_ends {P Q : ℕ → ℕ} (a e : ℕ) (hl : l ≤ c) (hr : c ≤ r)
    (h : P c ≤ Q c)
    (hs : ∀ i j, l ≤ i → i ≤ j → j ≤ r →
      P i + Q j + a*(j-i) = P j + Q i + e*(j-i)) :
    P l ≤ Q l ∨ P r ≤ Q r := by
  rcases le_total e a with he|he
  · have := hs l c le_rfl hl hr
    have := Nat.mul_le_mul_right (c-l) he
    omega
  have := hs c r hl hr le_rfl
  have := Nat.mul_le_mul_right (r-c) he
  omega

def lowAt (m : Params) (s c : ℕ) :=
  lowerQuotient (m.x*m.y) (m.n+(m.k+2)*(s+1)+m.q*c) (m.p-m.n-(m.k+2)-m.q)

def lowB (m : Params) (s : ℕ) := max 2 (lowAt m s m.x)

def lowC (m : Params) (s : ℕ) := max (lowB m s)
  (lowerQuotient (m.x*m.y) (m.n+(m.k+2)*(s+1)) (m.p-m.n-(m.k+2)))

def highB (m : Params) (s : ℕ) := min m.x
  (((m.n-1)*m.x+m.k*(1+s)*(m.x-s))/(m.k*(m.x-s)+4+(m.x-m.n)))

def possiblePrice (m : Params) (s : ℕ) : Bool :=
  let a := lowB m s
  let t := lowC m s
  t ≤ m.x && (price m.x m.n m.y m.k s a t ≤ m.n*m.x ||
    price m.x m.n m.y m.k s a m.x ≤ m.n*m.x)

theorem price_mono (n y k : ℕ) (hs : s ≤ u) (hl : l ≤ b) (hb : b ≤ c) (hc : c ≤ x) :
    price x n y k u l c ≤ price x n y k s b c := by
  unfold price
  rw [← weight_gap_exact (hl.trans hb) hc,← weight_gap_exact hb hc]
  have hm := weight_decreasing 1 c x (Nat.add_le_add_left hs 1)
  have ht := weight_decreasing 1 c x hl
  have := Nat.mul_le_mul_left k (show weight 1 c x (1+u)-weight 1 c x l ≤ weight 1 c x (1+s)-weight 1 c x b by omega)
  omega

theorem price_ends (hl : b ≤ l) (ht : l ≤ c) (hc : c ≤ x) (h : price x n y k s b c ≤ n*x) :
    price x n y k s b l ≤ n*x ∨ price x n y k s b x ≤ n*x := by
  apply linear_ends (P := price x n y k s b) (Q := fun _ => n*x)
    (k*(b-(1+s))+4+(x-n)) (y-x) ht hc h
  intro i j hi hij hj
  unfold price
  rw [show j-b = i-b+(j-i) by omega,show x-i=x-j+(j-i) by omega]
  nlinarith only [congrArg (fun a => (x-n)*a) (Nat.sub_add_cancel hij),Nat.sub_add_cancel hij]

theorem high_b_bound (hn : 1 ≤ n) (hb : b ≤ c)
    (h : price x n y k s b c ≤ n*x) :
    b ≤ ((n-1)*x+k*(1+s)*(x-s))/(k*(x-s)+4+(x-n)) := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < k*(x-s)+4+(x-n))]
  unfold price at h
  have ht : k*(b*(x-s)) ≤ k*((b-(1+s))*(x-s+(c-b)))+k*((1+s)*(x-s)) := by
    have h₁ := Nat.mul_le_mul_right (x-s) (show b ≤ (b-(1+s))+(1+s) by omega)
    have h₂ := Nat.mul_le_mul_left (b-(1+s)) (show x-s ≤ x-s+(c-b) by omega)
    rw [add_mul] at h₁
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  nlinarith only [h,ht,hb,Nat.mul_le_mul_left (x-n) hb,Nat.zero_le ((y-x)*(x-c)),
    congrArg (fun a => a*x) (Nat.sub_add_cancel hn)]

variable [NeZero p] {X B Y : Finset (ZMod p)}

theorem Profile.low_at (h : Profile X B Y s b c q k) (hs : s ≤ u) (hc : c ≤ v) :
    lowAt (paramsOf X B Y q k) u v ≤ b := by
  apply lower_quotient_le
  simp only [paramsOf]
  have := h.mass
  have := Nat.mul_le_mul_left (k+2) (show s+1 ≤ u+1 by omega)
  have := Nat.mul_le_mul_left q hc
  omega

theorem Profile.low_b (h : Profile X B Y s b c q k) (hs : s ≤ u) :
    lowB (paramsOf X B Y q k) u ≤ b :=
  max_le h.basic.1 (h.low_at hs h.basic.2.2)

theorem Profile.low_c (h : Profile X B Y s b c q k) (hs : s ≤ u) :
    lowC (paramsOf X B Y q k) u ≤ c := by
  refine max_le ((h.low_b hs).trans h.basic.2.1) (lower_quotient_le ?_)
  simp only [paramsOf]
  have ht := h.room
  have hm := h.mass
  have hs' := Nat.mul_le_mul_left (k+2) (show s+1 ≤ u+1 by omega)
  have hbc := Nat.mul_le_mul_left (p-B.card-(k+2)-q) h.basic.2.1
  have he := congrArg (fun a => a*c) (Nat.sub_add_cancel (by omega : q ≤ p-B.card-(k+2)))
  rw [add_mul] at he
  omega

theorem Profile.high_b (h : Profile X B Y s b c q k) :
    b ≤ highB (paramsOf X B Y q k) s :=
  le_min (h.basic.2.1.trans h.basic.2.2) (high_b_bound (n := B.card) (by have := h.many;omega)
    h.basic.2.1 h.price_bound)

theorem Profile.possible_price (h : Profile X B Y s b c q k) (hs : s ≤ u) :
    possiblePrice (paramsOf X B Y q k) u := by
  have ⟨_,hb,hc⟩ := h.basic
  have hu := h.low_b hs
  have hv := h.low_c hs
  obtain ⟨hl,hr⟩ := And.intro (hv.trans hc) (price_ends (le_max_left _ _) hv hc
    ((price_mono _ _ _ hs hu hb hc).trans h.price_bound))
  simp only [possiblePrice,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨hl,hr⟩

end Ouyang
