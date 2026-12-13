module

public import Ouyang.Absolute
public import Ouyang.Simultaneous

/-! Reduction of the conjecture to an explicitly bounded finite question. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T X Y : Finset (ZMod p)}

theorem prime_bound_of_avoids (hp : p.Prime) (hn : 2 ≤ B.card) (hx : B.card ≤ X.card)
    (he : X.card+Y.card+B.card = p+4) (h : Avoids X B Y) :
    p ≤ 4^((X.card-1)+(B.card-1)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hlt
  have ha : X.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  have hr := simultaneous_cut hp ha hb hlt
  obtain ⟨f,_,hd⟩ := map_of_avoids ha h
  have hc := card_le_univ (restricted X B f ∪ Y)
  rw [ZMod.card,card_union_of_disjoint hd] at hc
  have hl := rectifiable_bound hr hn hx f
  unfold LowerBound at hl
  omega

theorem prime_bound (hp : p.Prime) (ho : Obstruction A B T) :
    p ≤ 4^((min A.card T.card-1)+(B.card-1)) := by
  have ⟨hn,hx,_⟩ := absolute_obstruction hp ho
  obtain ⟨_,_,_,_,he,h⟩ := ho
  by_cases hm : A.card ≤ T.card
  · rw [min_eq_left hm]
    exact prime_bound_of_avoids hp (by omega) (by omega) (by omega) h
  · rw [min_eq_right (by omega)]
    have hc := prime_bound_of_avoids hp (by omega) (by rw [card_neg]; omega)
      (by rw [card_neg,card_neg]; omega) (avoids_dual h)
    rwa [card_neg] at hc

/-- Both directions hold. An upper bound alone does not certify a completed search. -/
theorem finite_obstruction :
    ¬ Conjecture ↔ ∃ (p : ℕ) (A B T : Finset (ZMod p)),
      p.Prime ∧ Obstruction A B T ∧ 9 ≤ B.card ∧
      B.card ≤ min A.card T.card ∧ min A.card T.card < 4096 ∧ p ≤ 4^8188 := by
  rw [counterexample_iff_obstruction]
  constructor
  · rintro ⟨p,A,B,T,hp,ho⟩
    have ⟨hn,hx,hu⟩ := absolute_obstruction hp ho
    refine ⟨p,A,B,T,hp,ho,hn,hx,hu,(prime_bound hp ho).trans ?_⟩
    apply Nat.pow_le_pow_right (by decide : 0 < 4)
    omega
  · rintro ⟨p,A,B,T,hp,ho,_⟩
    exact ⟨p,A,B,T,hp,ho⟩

end Ouyang
