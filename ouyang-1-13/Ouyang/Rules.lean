module

public import Ouyang.Costs

/-! Tamsayılı bir sertifikada kullanılabilen eşitsizlikler. -/
@[expose] public section
namespace Ouyang
open Finset
variable {p s b c q k i j : ℕ} [NeZero p] {X B Y S : Finset (ZMod p)} {z : Window}

theorem cross_step (X Y : Finset (ZMod p)) (i : ℕ) :
    ∑ u, (Packed.step i).get (hits X Y u) = (crossSize X Y i : ℤ) := by
  simp only [Packed.step_get,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem self_step (X : Finset (ZMod p)) (i : ℕ) :
    ∑ u ∈ off p, (Packed.step i).get (loss X X u) = (selfSize X i : ℤ) := by
  simp only [Packed.step_get,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

def crossCost (i : ℕ) (w r : ℤ) : Cost :=
  ⟨(Packed.step i).scale w,.empty,.empty,r⟩

theorem cross_valid {w r : ℤ} (h : w*(crossSize X Y i) ≤ r) :
    Cost.Valid X Y (crossCost i w r) := by
  simpa only [Cost.Valid,crossCost,Packed.scale_get,Packed.empty_get,← mul_sum,cross_step,
    sum_const_zero,add_zero] using h

def sideCost (left : Bool) (g t : Packed) (r : ℤ) : Cost :=
  if left then ⟨g,t,.empty,r⟩ else ⟨g,.empty,t,r⟩

theorem side_valid {left : Bool} {g t : Packed} {r : ℤ}
    (h : (∑ u, g.get (hits X Y u)) +
      (∑ u ∈ off p, t.get (loss (if left then X else Y) (if left then X else Y) u)) ≤ r) :
    Cost.Valid X Y (sideCost left g t r) := by
  cases left <;> simpa [Cost.Valid,sideCost] using h

def jump (i j d e w : ℕ) : Packed :=
  (((Packed.step i).scale d).add ((Packed.step j).scale e)).add ((Packed.step (i+j)).scale (-(w : ℤ)))

def jumpOK (p a i j d e w : ℕ) : Bool :=
  decide (2 ≤ a ∧ j ≤ i ∧ i ≤ a ∧ d ≤ w ∧ e ≤ w ∧
    d*(a*(a-1)) ≤ w*(p-1)*(a-i) ∧ (d+e)*(a*(a-1)) ≤ w*(p-1)*(a-j))

theorem jump_valid {d e w : ℕ} (hp : p.Prime) (S : Finset (ZMod p))
    (h : jumpOK p S.card i j d e w) :
    ∑ u ∈ off p, (jump i j d e w).get (loss S S u) ≤ 0 := by
  simp only [jumpOK,decide_eq_true_eq] at h
  obtain ⟨ha,hij,hi,hd,he,h₁,h₂⟩ := h
  have hle : (d : ℤ)*selfSize S i+e*selfSize S j ≤ (w : ℤ)*selfSize S (i+j) := by
    exact_mod_cast linear_growth hp S ha hij hi hd he h₁ h₂
  simp only [jump,Packed.add_get,Packed.scale_get,sum_add_distrib,← mul_sum,self_step]
  simp only [neg_mul]
  omega

def credit (z : Window) (k i : ℕ) := if z.sh ≤ i ∧ i+1 < z.bl then k else 0

theorem credit_valid (h : Profile X B Y s b c q k) (hz : z.contains s b c)
    (hs : S = X ∨ S = Y) (hi : i+1 < z.cl) :
    ((∑ u, ((Packed.step (i+1)).scale (-1)).get (hits X Y u)) +
      ∑ u ∈ off p, (Packed.step i).get (loss S S u)) ≤
        -((B.card : ℤ)+credit z k i) := by
  unfold Window.contains at hz
  have hm := h.transfer hs (by omega : i+1 < c)
  simp only [Packed.scale_get,← mul_sum,cross_step,self_step]
  simp only [neg_one_mul]
  unfold credit
  split_ifs at * <;> omega

inductive Rule where
  | first
  | low
  | next
  | top
  | peak
  | move (left : Bool) (i : ℕ)
  | slope (left : Bool) (i j d e w : ℕ)
  | square (i j : ℤ)
  | cube (i j : ℤ)

def Rule.check (m : Params) (z : Window) : Rule → Bool
  | .move _ i => decide (i+1 < z.cl)
  | .slope l i j d e w => jumpOK m.p (if l then m.x else m.y) i j d e w
  | .top => decide (1 ≤ z.bl)
  | .peak => decide (1 ≤ z.cl)
  | _ => true

def Rule.cost (m : Params) (z : Window) : Rule → Cost
  | .first => crossCost 1 (-1) (-(m.n : ℤ))
  | .low => crossCost (z.sh+1) (-1) (-((m.n : ℤ)+m.k+2))
  | .next => crossCost z.bh (-1) ((m.q : ℤ)-m.p)
  | .top => crossCost (z.bl-1) 1 ((m.p : ℤ)-m.q-1)
  | .peak => crossCost (z.cl-1) 1 ((m.p : ℤ)-1)
  | .move l i => sideCost l ((Packed.step (i+1)).scale (-1)) (.step i) (-((m.n : ℤ)+credit z m.k i))
  | .slope l i j d e w => sideCost l .empty (jump i j d e w) 0
  | .square i j => Cost.varianceCost m i j
  | .cube i j => Cost.thirdCost m i j

theorem Rule.valid (h : Profile X B Y s b c q k) (hz : z.contains s b c)
    (r : Rule) (hr : r.check (paramsOf X B Y q k) z) :
    Cost.Valid X Y (r.cost (paramsOf X B Y q k) z) := by
  have hbox := hz
  unfold Window.contains at hbox
  cases r with
  | first =>
    apply cross_valid
    simp only [paramsOf,neg_one_mul]
    have := h.first
    omega
  | low =>
    apply cross_valid
    simp only [paramsOf,neg_one_mul]
    have := h.low.trans (cross_mono X Y (by omega : s+1 ≤ z.sh+1))
    omega
  | next =>
    apply cross_valid
    simp only [paramsOf,neg_one_mul]
    have := cross_partition X Y b
    have := h.next
    have := cross_mono X Y (by omega : b ≤ z.bh)
    omega
  | top =>
    simp only [check,decide_eq_true_eq] at hr
    apply cross_valid
    simp only [paramsOf,one_mul]
    have := h.rare (by omega : z.bl-1 < b)
    omega
  | peak =>
    simp only [check,decide_eq_true_eq] at hr
    apply cross_valid
    simp only [paramsOf,one_mul]
    have := h.finite_peak (by omega : z.cl-1 < c)
    omega
  | move l i =>
    apply side_valid
    exact credit_valid h hz (by cases l <;> simp) (of_decide_eq_true hr)
  | slope l i j d e w =>
    apply side_valid
    simp only [Packed.empty_get,sum_const_zero,zero_add]
    apply jump_valid h.prime
    cases l <;> simpa [Rule.check,paramsOf] using hr
  | square i j => exact Cost.valid_variance X B Y q k i j
  | cube i j => exact Cost.valid_third X B Y q k i j

structure Line where
  factor : ℕ
  rule : Rule

def combine (m : Params) (z : Window) : List Line → Cost
  | [] => .empty
  | l::ls => ((l.rule.cost m z).scale l.factor).add (combine m z ls)

theorem combine_valid (h : Profile X B Y s b c q k) (hz : z.contains s b c)
    (ls : List Line) (hl : ls.all fun l => l.rule.check (paramsOf X B Y q k) z) :
    Cost.Valid X Y (combine (paramsOf X B Y q k) z ls) := by
  induction ls with
  | nil => exact Cost.valid_empty _ _
  | cons l ls ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hl
    exact ((l.rule.valid h hz hl.1).scale _).add (ih hl.2)

end Ouyang
