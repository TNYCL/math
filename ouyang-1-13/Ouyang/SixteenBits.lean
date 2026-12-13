module

public import Ouyang.FlatSmall

/-! Asal sınırı ile satır sınırını birlikte kullanma. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T X Y : Finset (ZMod p)}

theorem split_limit (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) :
    p < 16*X.card ∨ (X.card ≤ 63 ∧ p < 49152) := by
  by_cases hlarge : 64 ≤ X.card
  · exact Or.inl (proportional_limit hp ho hn hx hy he h hlarge)
  right
  refine ⟨by omega,?_⟩
  by_contra! hbig
  have hfull : X.card*(p-Y.card)+4 ≤ p := by
    have := Nat.mul_le_mul (show X.card ≤ 63 by omega) (show p-Y.card ≤ 122 by omega)
    omega
  exact no_flat_small hp ho hn hx hy he h hbig (flat_side hp ho hn hx hy he h hfull)

theorem sixteen_bit_prime (hp : p.Prime) (ho : Obstruction A B T) : p < 2^16 := by
  have ⟨hn,hx,habs⟩ := absolute_obstruction hp ho
  have ⟨_,_,_,_,he,h⟩ := ho
  by_cases ht : A.card ≤ T.card
  · have := split_limit hp ho hn (by omega) ht (by omega) h
    norm_num
    omega
  · have hl := split_limit hp ho hn (by rw [card_neg];omega) (by rw [card_neg,card_neg];omega)
      (by rw [card_neg,card_neg]; omega) (avoids_dual h)
    rw [card_neg] at hl
    norm_num
    omega

theorem sixteen_bit_bound (hp : p.Prime) (hbig : 2^16 ≤ p)
    (A B : Finset (ZMod p)) (f : ZMod p → ZMod p) (hb : B.Nonempty) (hx : B.card ≤ A.card)
    (hcap : A.card+2*B.card ≤ p) : LowerBound A B f := by
  by_contra hbad
  obtain ⟨T,ho⟩ := obstruction_of_failure hp (card_pos.mp (hb.card_pos.trans_le hx)) hb hx hcap hbad
  exact (sixteen_bit_prime hp ho).not_ge hbig

theorem sixteen_bit_obstruction :
    ¬ Conjecture ↔ ∃ (p : ℕ) (A B T : Finset (ZMod p)),
      p.Prime ∧ Obstruction A B T ∧ 9 ≤ B.card ∧
      B.card ≤ min A.card T.card ∧ min A.card T.card < 4096 ∧ p < 2^16 := by
  rw [counterexample_iff_obstruction]
  constructor
  · rintro ⟨p,A,B,T,hp,ho⟩
    have ⟨hn,hx,hu⟩ := absolute_obstruction hp ho
    exact ⟨p,A,B,T,hp,ho,hn,hx,hu,sixteen_bit_prime hp ho⟩
  · rintro ⟨p,A,B,T,hp,ho,_⟩
    exact ⟨p,A,B,T,hp,ho⟩

end Ouyang
