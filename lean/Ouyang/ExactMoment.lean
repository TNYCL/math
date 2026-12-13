module

public import Ouyang.DenseShift

/-! A moment inequality retaining the difference in size between the two sides. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {x y p n c L v r k q a b : ℕ} {X Y B : Finset (ZMod p)}

theorem precise_numeric (hy : x ≤ y) (hc : c ≤ x) (hl : L+c=y+r)
    (hm : x*L+v+(c+x+r)*(x*y)+n*(c*(x+r)) ≤
      x*y+x*x*L+p*(c*(x+r))+n*(r*(c+x))) :
    v + x*r + (x+y+n)*(c*(x+r)) + r*((y-x)*(x-c)) ≤
      p*(c*(x+r)) + (2*r+1)*(x*c) + n*(r*(c+x)) := by
  have he : (y-x)*(x-c)+x*x+y*c=x*y+x*c := by
    nlinarith only [congrArg (fun t => t*x) (Nat.sub_add_cancel hy),
      congrArg (fun t => t*c) (Nat.sub_add_cancel hy),
      congrArg (fun t => (y-x)*t) (Nat.sub_add_cancel hc)]
  nlinarith only [hm,congrArg (fun t => r*t) he,congrArg (fun t => x*t) hl,
    congrArg (fun t => x*x*t) hl]

theorem precise_bound [NeZero p] (hp : p.Prime) (hodd : 2 < p) (hb : B.Nonempty)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y)
    (hc : 1 < c) (hpeak : ∃ z, hits X Y z = c) (hmax : ∀ z, hits X Y z ≤ c)
    (hg : Expansion B q k) (P R : Finset (ZMod p))
    (hp₁ : k ≤ P.card) (hp₂ : P ⊆ Bᶜ) (hp₃ : ∀ u ∈ P, hits X Y u ≤ a)
    (hr₁ : q+1 ≤ R.card) (hr₂ : R ⊆ Bᶜ) (hr₃ : ∀ u ∈ R, b ≤ hits X Y u) :
    k * (weight 1 c X.card a - weight 1 c X.card b) + X.card + 4*c +
      (X.card-B.card)*c + (Y.card-X.card)*(X.card-c) ≤ B.card*X.card := by
  have hsmall : c ≤ X.card := by
    obtain ⟨z,rfl⟩ := hpeak
    exact hits_le _ _ _
  let L := Y.card+1-c
  have hl : L+c = Y.card+1 := by unfold L; omega
  have hg' := extra_weight hp hodd hb h hc hpeak hg P R hp₁ hp₂ hp₃ hr₁ hr₂ hr₃
  have hupper := moment_with_gain (B := B) hl hg'
  have hw := weight_sum 1 hmax hsmall
  have hwB := weight_on_rows (r := 1) h hc.le
  rw [← sum_add_sum_compl B (fun v => weight 1 c X.card (hits X Y v))] at hw
  have hm := precise_numeric (p := p) (n := B.card) (v := k * (weight 1 c X.card a - weight 1 c X.card b))
    hy hsmall hl (by omega)
  rw [he] at hm
  nlinarith only [hm,congrArg (fun t => t*c) (Nat.sub_add_cancel hx)]

theorem accurate_two (hp : p.Prime) (hb : B.Nonempty) (hx : B.card ≤ X.card)
    (hy : X.card ≤ Y.card) (h : ∀ b ∈ B, hits X Y b ≤ 2)
    (he : p+4 ≤ X.card + Y.card + B.card) (hsize : 9 ≤ X.card) :
    ∃ c, 2 < c ∧ c ≤ X.card ∧ X.card*Y.card+B.card*c ≤ 2*B.card+p*c ∧
    X.card*2+(X.card+Y.card+B.card)*(c*(X.card+2))+2*((Y.card-X.card)*(X.card-c)) ≤
      p*(c*(X.card+2)) + 5*(X.card*c) + B.card*(2*(c+X.card)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let c := hits X Y z
  have hmax (u) : hits X Y u ≤ c := hz _ (mem_univ _)
  have hcx : c ≤ X.card := hits_le _ _ _
  have havg := max_hits_bound (r := 2) h hmax
  rw [mul_comm B.card 2] at havg
  have hc : 2 < c := by
    by_contra! hbad
    nlinarith only [hx,hy,he,hsize,havg,Nat.mul_le_mul_left p hbad,
      Nat.mul_le_mul_right Y.card hsize,Nat.zero_le (B.card*c)]
  let L := Y.card+2-c
  have hl : L+c=Y.card+2 := by unfold L;omega
  have hupper := moment_upper hp hb h hc ⟨z,rfl⟩ hl
  have hw := weight_sum 2 hmax hcx
  have hwB := weight_on_rows h hc.le
  rw [← sum_add_sum_compl B (fun v => weight 2 c X.card (hits X Y v))] at hw
  exact ⟨c,hc,hcx,havg,by simpa only [zero_add] using precise_numeric (p := p) (n := B.card) (v := 0) hy hcx hl (by omega)⟩

private theorem wide_two_numeric (hc : 2 < c) (hc' : c ≤ x) (hy : x+n ≤ y+1)
    (hm : x*2+(x+y+n)*(c*(x+2))+2*((y-x)*(x-c)) ≤
      p*(c*(x+2)) + 5*(x*c) + n*(2*(c+x))) (hne : 1 ≤ n) :
    (x+y+n)*(x+2)+2 ≤ p*(x+2)+5*x+4*n := by
  have hle := Nat.mul_le_mul_right (x-c) (show n ≤ y-x+1 by omega)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < c)
  nlinarith only [hm,hle,Nat.sub_add_cancel hc',
    congrArg (fun t => n*t) (Nat.sub_add_cancel hc')]

theorem wide_two (hp : p.Prime) (hb : B.Nonempty) (hx : B.card ≤ X.card)
    (hy : X.card+B.card ≤ Y.card+1) (h : ∀ b ∈ B, hits X Y b ≤ 2)
    (he : p+4 ≤ X.card + Y.card + B.card) (hsize : 9 ≤ X.card) :
    (X.card+Y.card+B.card)*(X.card+2)+2 ≤ p*(X.card+2)+5*X.card+4*B.card := by
  have hn := hb.card_pos
  obtain ⟨c,hc,hc',_,hm⟩ := accurate_two hp hb hx (by omega) h he hsize
  exact wide_two_numeric hc hc' hy hm hn

theorem wide_shift {d : ZMod p} (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hbig : 4*X.card+1 ≤ p) (hd : loss B B d < B.card) :
    (4+loss X X d)*(X.card+loss X X d+2)+2+4*loss B B d ≤
      loss B B d*(X.card+loss X X d+2)+5*(X.card+loss X X d)+4*B.card := by
  have hs := shift_control hp hx (by omega) (by omega) h d hd
  by_cases hlow : loss X X d < loss B B d
  · have he := Nat.mul_le_mul_left (X.card+loss X X d+2) hlow.le
    nlinarith only [he,hn,hd,hx,Nat.zero_le (loss X X d)]
  let C := B.filter fun b => b+d ∈ B
  let U := shifted X d ∪ X
  have hc : C.card+loss B B d=B.card := hits_loss B B d
  have hu : X.card+loss X X d=U.card := by rw [Nat.add_comm]; exact card_sdiff_add_card _ _
  have hpairs (b) (hb : b ∈ C) : hits U Y b ≤ 2 := by
    obtain ⟨hb,hbd⟩ := mem_filter.mp hb
    have h₁ : hits X Y b ≤ 1 := h b hb
    have h₂ : hits X Y (b+d) ≤ 1 := h _ hbd
    have hshift : shifted U b = shifted X (b+d) ∪ shifted X b := by
      unfold U
      rw [shifted_singleton,union_add,shifted_singleton X d,add_assoc,
        singleton_add_singleton,add_comm d b,shifted_singleton,shifted_singleton]
    rw [hits_inter,hshift,union_inter_distrib_right]
    rw [hits_inter] at h₁ h₂
    exact (card_union_le _ _).trans (by omega)
  have hmul := wide_two hp (show C.Nonempty from card_pos.mp (by omega)) (by omega)
    (by omega) hpairs (by omega) (by omega)
  rw [hu]
  have heq : U.card+Y.card+C.card+loss B B d = p+4+loss X X d := by omega
  nlinarith only [hmul,hc,congrArg (fun k => k*(U.card+2)) heq]

end Ouyang
