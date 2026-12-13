module

public import Ouyang.UnionShift
public import Ouyang.RangeTests

/-!
Birleşimle elde edilen iki isabet testinin uç noktaları. Arama yalnızca
altı olası kaydırmayı sırayla değerlendirir.
-/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p x y n m u v s t b c q k l h a : ℕ}

def twoLeft (x y m w : ℕ) := x*2+(x+y+m)*(w*(x+2))+2*((y-x)*(x-w))
def twoRight (p x m w : ℕ) := p*(w*(x+2))+5*(x*w)+m*(2*(w+x))

def twoTest (p x y m v u c : ℕ) : Bool :=
  let z := max c (lowerQuotient (x*y) (m*2+v*(u+1)) (p-m-v))
  z ≤ x && (twoLeft x y m z ≤ twoRight p x m z || twoLeft x y m x ≤ twoRight p x m x)

theorem TwoPossible.test (h : TwoPossible p x y m v u c) : twoTest p x y m v u c := by
  obtain ⟨w,hw,hw',hm,hr⟩ := h
  have hl := max_le hw (lower_quotient_le hm)
  simp only [twoTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨hl.trans hw',?_⟩
  apply linear_ends (P := twoLeft x y m) (Q := twoRight p x m)
    ((x+y+m)*(x+2)) (2*(y-x)+p*(x+2)+5*x+m*2) hl hw' hr
  intro i j _ hij hj
  unfold twoLeft twoRight
  rw [show x-i=x-j+(j-i) by omega]
  nlinarith only [congrArg (fun a => (x+y+m)*(x+2)*a) (Nat.sub_add_cancel hij),
    congrArg (fun a => (p*(x+2)+5*x+m*2)*a) (Nat.sub_add_cancel hij)]

def shiftedTest (p x y n l h c u : ℕ) : Bool :=
  twoTest p (min (x+u) y) (max (x+u) y) (n-h) (h+l) u c

def bestShift (f : ℕ → Bool) (h : ℕ) : ℕ → ℕ
  | 0 => h
  | i+1 => if f (h+i+1) then h+i+1 else bestShift f h i

theorem best_shift_le {f : ℕ → Bool} {i : ℕ} (hu : u ≤ h+i) (ht : h < u → f u) :
    u ≤ bestShift f h i := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [bestShift]
    split
    · omega
    rename_i hno
    refine ih ?_
    by_contra! hl
    exact hno (by rw [← show u=h+i+1 by omega];exact ht (by omega))

def shiftLimit (m : Params) (l h c : ℕ) :=
  min (bestShift (shiftedTest m.p m.x m.y m.n l h c) h 6)
      (bestShift (shiftedTest m.p m.y m.x m.n l h c) h 6)

variable [NeZero p] {X B Y : Finset (ZMod p)} {d : ZMod p}

theorem single_limit (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : B.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (hav : Avoids X B Y)
    (hlo : l ≤ loss B B d) (hhi : loss B B d ≤ h) (hlen : h < B.card)
    (hc : ∃ z, c ≤ hits X Y z) :
    loss X X d ≤ bestShift (shiftedTest p X.card Y.card B.card l h c) h 6 := by
  have hu := shift_control hp hx hy (by omega) hav d (by omega)
  apply best_shift_le (by omega)
  intro hh
  exact (shifted_two hp hn hx hy he hav hlo hhi hlen hh hc).test

theorem Profile.shift_limit (hp : Profile X B Y s b c q k) (hd : d ≠ 0)
    (hlo : l ≤ loss B B d) (hhi : loss B B d ≤ h) (hlen : h < B.card) (ht : t ≤ c) :
    s ≤ shiftLimit (paramsOf X B Y q k) l h t := by
  have ⟨u,hu⟩ := hp.peak
  have h₁ := hp.small
  have h₂ := hp.order
  have h₃ := hp.total
  have h₄ := hp.many
  have hm := hp.bound d hd
  refine le_min (hm.1.trans (single_limit hp.prime h₄ h₁ (h₁.trans h₂) h₃ hp.avoid
    hlo hhi hlen ⟨u,ht.trans hu.ge⟩)) (hm.2.trans ?_)
  have ha : Avoids Y (-B) X := by
    intro b hb
    obtain ⟨v,hv,rfl⟩ := mem_neg.mp hb
    change hits Y X (-v) ≤ 1
    rw [hits_reverse];exact hp.avoid v hv
  have hl : l ≤ loss (-B) (-B) d := by rw [loss_neg_both];exact hlo
  have hr : loss (-B) (-B) d ≤ h := by rw [loss_neg_both];exact hhi
  have hb := card_neg B
  have hn := single_limit hp.prime (by omega) (by omega) (by omega) (by omega) ha
    hl hr (by omega) (c := t) ⟨-u,by rw [hits_reverse];omega⟩
  rw [hb] at hn
  exact hn

end Ouyang
