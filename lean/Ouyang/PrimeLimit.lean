module

public import Ouyang.Compress

/-! Short runs and a large peak reduce the absolute prime bound to 2^25. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

theorem no_order (hp : p.Prime) (hn : 2 ≤ B.card) (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) (hr : Rectifiable X B) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,_,hd⟩ := map_of_avoids (show X.Nonempty from card_pos.mp (by omega)) h
  have hc := card_le_univ (restricted X B f ∪ Y)
  rw [ZMod.card,card_union_of_disjoint hd] at hc
  have hl := rectifiable_bound hr hn hx f
  unfold LowerBound at hl
  omega

private theorem order_three (hp : p.Prime) (hbig : 33554432 ≤ p)
    (hb : B.Nonempty) (hx : B.card ≤ X.card) (hxs : X.card ≤ 33)
    (hd : d ≠ 0) (hl : loss B B d ≤ 3) : Rectifiable X B := by
  have hn := hb.card_pos
  have hm := Nat.pow_le_pow_right (by decide : 0 < 100)
    (show loss B B d-1 ≤ 2 by omega)
  obtain ⟨u,e,t,he,_,_,_,hs⟩ := compress_starts hp hd (by omega) hb
    (by decide : 2 ≤ 100) hm (by norm_num; omega)
  apply cut_by_count hp he (card_pos.mp (by omega)) hs
  have h₁ := Nat.mul_le_mul_right (2*((p-1)/100)+B.card*100^2) hxs
  norm_num at h₁ ⊢
  omega

private theorem order_four (hp : p.Prime) (hbig : 33554432 ≤ p)
    (hb : B.Nonempty) (hx : B.card ≤ X.card) (hxs : X.card ≤ 21)
    (hd : d ≠ 0) (hl : loss B B d ≤ 4) (hs : loss X X d ≤ 10) : Rectifiable X B := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 28)
    (show loss B B d-1 ≤ 3 by omega)
  obtain ⟨u,e,t,he,_,ht,heq,hspan⟩ := compress_starts hp hd (by omega) hb
    (by decide : 2 ≤ 28) hm (by norm_num; omega)
  apply cut_by_runs hp hd he (by omega) (by norm_num; omega) heq hspan
  have ht' := Nat.mul_le_mul hxs ht
  have h₁ := Nat.mul_le_mul_right (2*((p-1)/28)+B.card*28^3+X.card*t) hs
  norm_num at h₁ ht' ⊢
  omega

private theorem flat_three_size {x : ℕ} (h : 3*((x-(1+10))*(x-10))+5*x ≤ x*x) :
    x ≤ 21 := by
  by_contra! hlt
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hlt
  rw [hv,show 22+v-(1+10) = 11+v by omega,show 22+v-10=12+v by omega] at h
  nlinarith

theorem limit_side (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) (habs : X.card < 4096) :
    p < 33554432 := by
  by_contra! hbig
  have hb := ho.2.1
  have hfull : X.card*(p-Y.card)+4 ≤ p := by
    have := Nat.mul_le_mul (show X.card ≤ 4095 by omega) (show p-Y.card ≤ 8186 by omega)
    omega
  have h33 := flat_side hp ho hn hx hy he h hfull
  by_cases h₃ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 3
  · obtain ⟨d,hd,hl⟩ := h₃
    exact no_order hp (by omega) hx he h (order_three hp hbig hb hx h33 hd hl)
  push Not at h₃
  by_cases h₄ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 4
  · obtain ⟨d,hd,hl⟩ := h₄
    have hsize : (2*B.card)^3<p := by
      have := Nat.pow_le_pow_left (show 2*B.card ≤ 66 by omega) 3
      norm_num at this
      omega
    have hg : Expansion B 1 3 := tight_expansion (t := 1) hp hb hsize h₃
    have hs : loss X X d ≤ 10 := (shift_control hp hx (by omega) (by omega) h d
      (by omega)).trans (by omega)
    have := h₃ d hd
    have h21 := flat_three_size (peak_gain hp hn hx hy he h hfull hg (by decide)
      (show 3 ≤ loss B B d by omega) hs)
    exact no_order hp (by omega) hx he h (order_four hp hbig hb hx h21 hd hl hs)
  push Not at h₄
  have hsize : (2*B.card)^4<p := by
    have := Nat.pow_le_pow_left (show 2*B.card ≤ 66 by omega) 4
    norm_num at this
    omega
  have hg : Expansion B 1 4 := tight_expansion (t := 2) hp hb hsize h₄
  obtain ⟨d,hd,hs⟩ := half_shift hp (by omega) hx he h
  have := h₄ d hd
  exact no_flat_four (by omega) hs (peak_gain hp hn hx hy he h hfull hg (by decide)
    (show 4 ≤ loss B B d by omega) le_rfl)

/-- Any prime at which the conjecture fails fits in 25 bits. -/
theorem prime_limit (hp : p.Prime) (ho : Obstruction A B T) : p < 2^25 := by
  have ⟨hn,hx,habs⟩ := absolute_obstruction hp ho
  have ⟨_,_,_,_,he,h⟩ := ho
  by_cases ht : A.card ≤ T.card
  · exact limit_side hp ho hn (by omega) ht (by omega) h (by omega)
  · exact limit_side hp ho hn (by rw [card_neg];omega) (by rw [card_neg,card_neg];omega)
      (by rw [card_neg,card_neg]; omega) (avoids_dual h) (by rw [card_neg]; omega)

/-- The result for all large primes, independently of the number of rows. -/
theorem large_prime_bound (hp : p.Prime) (hbig : 2^25 ≤ p)
    (A B : Finset (ZMod p)) (f : ZMod p → ZMod p) (hb : B.Nonempty) (hx : B.card ≤ A.card)
    (hcap : A.card+2*B.card ≤ p) : LowerBound A B f := by
  by_contra hbad
  obtain ⟨T,ho⟩ := obstruction_of_failure hp (card_pos.mp (hb.card_pos.trans_le hx)) hb hx hcap hbad
  exact (prime_limit hp ho).not_ge hbig

theorem bounded_obstruction :
    ¬ Conjecture ↔ ∃ (p : ℕ) (A B T : Finset (ZMod p)),
      p.Prime ∧ Obstruction A B T ∧ 9 ≤ B.card ∧
      B.card ≤ min A.card T.card ∧ min A.card T.card < 4096 ∧ p < 2^25 := by
  rw [counterexample_iff_obstruction]
  constructor
  · rintro ⟨p,A,B,T,hp,ho⟩
    have ⟨hn,hx,hu⟩ := absolute_obstruction hp ho
    exact ⟨p,A,B,T,hp,ho,hn,hx,hu,prime_limit hp ho⟩
  · rintro ⟨p,A,B,T,hp,ho,_⟩
    exact ⟨p,A,B,T,hp,ho⟩

end Ouyang
