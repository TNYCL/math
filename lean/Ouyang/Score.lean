module

public import Ouyang.Quadratic

/-! A linear cost on the possible range of the largest intersection. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {x y p n m s k t c b q : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

def charge (x b s k t c : ℕ) :=
  k*((b-(1+s))*(x-s+(c-b)))+(b-(1+t))*(x-t+(c-b))+x+4*c

theorem weight_gap_exact (hb : b ≤ c) (hc : c ≤ x) (s : ℕ) :
    weight 1 c x (1+s) - weight 1 c x b = (b-(1+s))*(x-s+(c-b)) := by
  by_cases hs : b ≤ 1+s
  · rw [Nat.sub_eq_zero_of_le (weight_decreasing _ _ _ hs),Nat.sub_eq_zero_of_le hs,zero_mul]
  have hu := weight_identity 1 (by omega : 1+s ≤ c) hc
  have hv := weight_identity 1 hb hc
  have he : x-s+(c-b)+s+b=x+c := by omega
  have he' := Nat.sub_add_cancel (show 1+s ≤ b by omega)
  have := weight_decreasing 1 c x (by omega : 1+s ≤ b)
  nlinarith only [hu,hv,Nat.sub_add_cancel this,
    congrArg (fun t => t*(b-(1+s))) he,congrArg (fun t => t*(s+b)) he',
    congrArg (fun t => t*(x+c)) he']

theorem charge_slope (hc : b ≤ c) (s k t : ℕ) :
    charge x b s k t c = charge x b s k t b +
      (k*(b-(1+s))+(b-(1+t))+4)*(c-b) := by
  unfold charge
  rw [Nat.sub_self]
  nlinarith only [Nat.sub_add_cancel hc]

theorem charge_endpoints (hx : n ≤ m) (hy : y ≤ p)
    (hb : b ≤ c) (hc : c ≤ x) (s k t : ℕ)
    (hl : m*x < charge x b s k t b+(x-m)*b+(y-x)*(x-b))
    (hr : m*x < charge x b s k t x+(x-m)*x)
    (h : charge x b s k t c+(x-n)*c+(p-x)*(x-c) ≤ n*x) : False := by
  have hu : charge x b s k t c+(x-m)*c+(y-x)*(x-c) ≤ m*x :=
    (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right c (Nat.sub_le_sub_left hx x)))
      (Nat.mul_le_mul_right (x-c) (Nat.sub_le_sub_right hy x))).trans
        (h.trans (Nat.mul_le_mul_right x hx))
  let u := k*(b-(1+s))+(b-(1+t))+4
  have hbase : charge x b s k t c = charge x b s k t b+u*(c-b) :=
    charge_slope hb s k t
  have hlast : charge x b s k t x = charge x b s k t b+u*(x-b) :=
    charge_slope (hb.trans hc) s k t
  by_cases hcmp : y-x ≤ u+(x-m)
  · nlinarith only [hu,hbase,hl,Nat.mul_le_mul_right (c-b) hcmp,
      congrArg (fun t => (x-m)*t) (Nat.sub_add_cancel hb),
      congrArg (fun t => (y-x)*t) (show x-c+(c-b)=x-b by omega)]
  · nlinarith only [hu,hbase,hlast,hr,Nat.mul_le_mul_right (x-c) (not_le.mp hcmp).le,
      congrArg (fun t => (x-m)*t) (Nat.sub_add_cancel hc),
      congrArg (fun t => u*t) (show x-c+(c-b)=x-b by omega)]

theorem accurate_charge [NeZero p] (hp : p.Prime) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hg : Expansion B q k) (hq : q ≤ 3) (hk : k ≤ loss B B d) (hs : loss X X d ≤ s)
    (hb : 1 < b) (hr : 4 ≤ (atLeast X Y b).card) :
    ∃ c, b ≤ c ∧ c ≤ X.card ∧
      charge X.card b s k X.card c+(X.card-B.card)*c+(Y.card-X.card)*(X.card-c) ≤
        B.card*X.card := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let c := hits X Y z
  have hmax (u) : hits X Y u ≤ c := hz _ (mem_univ _)
  have hcx : c ≤ X.card := hits_le _ _ _
  let R := atLeast X Y b
  change 4 ≤ R.card at hr
  have hr' (v) (hv : v ∈ R) : b ≤ hits X Y v := mem_atLeast.mp hv
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < R.card by omega)
  have hbc := (hr' u hu).trans (hmax u)
  let P := shifted B d \ B
  have hp₁ : k ≤ P.card := hk
  have hp₂ : P ⊆ Bᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hp₃ (v) (hv : v ∈ P) : hits X Y v ≤ 1+s := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    exact (hits_shift X Y w d).1.trans (Nat.add_le_add (h w hw) hs)
  have hr₂ : R ⊆ Bᶜ := fun v hv => mem_compl.mpr fun hm =>
    hb.not_ge ((hr' v hv).trans (h v hm))
  have hm := precise_bound hp (by omega) (card_pos.mp (by omega)) hx hy he h
    (by omega : 1 < c) ⟨z,rfl⟩ hmax hg P R hp₁ hp₂ hp₃ (by omega) hr₂ hr'
  rw [weight_gap_exact hbc hcx] at hm
  exact ⟨c,hbc,hcx,by unfold charge;rw [Nat.sub_eq_zero_of_le (by omega : b ≤ 1+X.card),zero_mul];omega⟩

theorem short_second_step [NeZero p] (hp : p.Prime) (ho : Obstruction A B T)
    (hn : 9 ≤ B.card) (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) (hd : d ≠ 0)
    (hr : loss B B d ≤ 3) : B.card+5 ≤ (below (hits X Y) 13).card := by
  let V : Finset (ZMod p) := {0,d,-d}
  have hv : V.card = 3 := three_steps hp (by omega) hd
  have hv' : V.Nonempty := card_pos.mp (by omega)
  have hl (v) (hv : v ∈ V) : loss B B v ≤ 3 := by
    simp only [V,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · rw [loss_zero];omega
    · exact hr
    · rw [loss_self_neg];exact hr
  have hsub : B+(V+V) ⊆ below (hits X Y) 13 := by
    intro z hz
    obtain ⟨w,hw,u,hu,rfl⟩ := mem_add.mp hz
    obtain ⟨v,hv,v',hv',rfl⟩ := mem_add.mp hu
    have := (self_loss_add B v v').trans (Nat.add_le_add (hl v hv) (hl v' hv'))
    have hs := shift_control hp hx (by omega) (by omega) h (v+v') (by omega)
    exact mem_below.mpr ((hits_shift X Y w (v+v')).1.trans
      (Nat.add_le_add (h w hw) (by omega : loss X X (v+v') ≤ 12)))
  have hc := ZMod.cauchy_davenport hp hv' hv'
  have := (strong_growth hp ho (by omega) (Q := V+V) (by omega)).trans (card_le_card hsub)
  omega

theorem twin_charge [NeZero p] (hp : p.Prime) (ho : Obstruction A B T) (hn : 65 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hd : d ≠ 0) (hk : 2 ≤ loss B B d) (hs : loss B B d ≤ 3)
    (hb : 1 < b) (hr : 4 ≤ (atLeast X Y b).card) :
    ∃ c, b ≤ c ∧ c ≤ X.card ∧
      charge X.card b 9 2 12 c+(X.card-B.card)*c+(Y.card-X.card)*(X.card-c) ≤
        B.card*X.card := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let c := hits X Y z
  have hmax (u) : hits X Y u ≤ c := hz _ (mem_univ _)
  have hcx : c ≤ X.card := hits_le _ _ _
  let R := atLeast X Y b
  change 4 ≤ R.card at hr
  have hr' (v) (hv : v ∈ R) : b ≤ hits X Y v := mem_atLeast.mp hv
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < R.card by omega)
  have hbc := (hr' u hu).trans (hmax u)
  let P := shifted B d \ B
  have hp₁ : 2 ≤ P.card := hk
  have hp₂ : P ⊆ Bᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hp₃ (v) (hv : v ∈ P) : hits X Y v ≤ 1+9 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    have hs := shift_control hp hx (by omega) (by omega) h d (by omega)
    exact (hits_shift X Y w d).1.trans (Nat.add_le_add (h w hw) (by omega))
  have hr₂ : R ⊆ Bᶜ := fun v hv => mem_compl.mpr fun hm =>
    hb.not_ge ((hr' v hv).trans (h v hm))
  have he' := short_second_step hp ho (by omega) hx hy he h hd hs
  have hg := wide_extra hp ho hn h (show 1 < c by omega) ⟨z,rfl⟩ P R
    (by decide : 1+9 ≤ 13) hp₁ hp₂ hp₃ he' hr hr₂ hr'
  rw [Nat.add_assoc] at hg
  have hl : Y.card+1-c+c=Y.card+1 := by omega
  have hupper := moment_with_gain (B := B) hl hg
  have hw := weight_sum 1 hmax hcx
  have hwB := weight_on_rows (r := 1) (c := c) h (by omega)
  rw [← sum_add_sum_compl B (fun v => weight 1 c X.card (hits X Y v))] at hw
  have hm := precise_numeric (p := p) (n := B.card) (v :=
    2*(weight 1 c X.card (1+9)-weight 1 c X.card b)+
      (weight 1 c X.card 13-weight 1 c X.card b)) hy hcx hl (by omega)
  rw [he,show 13=1+12 by decide,weight_gap_exact hbc hcx 9,weight_gap_exact hbc hcx 12] at hm
  refine ⟨c,hbc,hcx,?_⟩
  unfold charge
  nlinarith only [hm,congrArg (fun t => t*c) (Nat.sub_add_cancel hx)]

end Ouyang
