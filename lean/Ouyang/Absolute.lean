module

public import Ouyang.SlowShift
public import Ouyang.Eight

/-!
Absolute bounds for the smaller side and the number of rows, uniform in the prime. The proof
uses no finite search.
-/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T X Y : Finset (ZMod p)} {f : ZMod p → ZMod p}

private theorem no_large_side (hp : p.Prime) (ho : Obstruction A B T)
    (hn : 8 ≤ B.card) (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card = p+4) (h : Avoids X B Y)
    (hbig : 4096 ≤ X.card) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn' : 4 ≤ B.card := by omega
  have hb := ho.2.1
  have hodd : 2 < p := by omega
  have hlin := linear_side hp hn' hx hy he h
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let c := hits X Y z
  have hmax (u) : hits X Y u ≤ c := hz _ (mem_univ _)
  have hpeak : ∃ u, hits X Y u = c := ⟨z,rfl⟩
  have havg := max_hits_bound (r := 1) h hmax
  rw [mul_one] at havg
  have hhalf := maximum_bound hn' hx hy he havg
  by_cases h₅ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 5
  · obtain ⟨d,hd,hd'⟩ := h₅
    have hlo : 2 ≤ loss B B d := by
      by_contra! hh
      exact no_run_obstruction hp ho (Or.inr ⟨hd,by omega⟩)
    have hg : Expansion B 3 2 := by
      intro Q hq
      have h₁ := strong_growth hp ho hn hq
      omega
    exact no_small_shift hp hodd hb hx hy he h hpeak hmax hbig hhalf hn' hg hd hlo hd'
  push Not at h₅
  by_cases h₁₅ : ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 15
  · obtain ⟨d,hd,hd'⟩ := h₁₅
    have hg : Expansion B 1 3 := by
      intro Q hq
      have h₁ := growth_of_no_direction hp hb (Q := Q) (t := 1) (by omega)
        (fun v hv => h₅ v hv)
      omega
    have hs : loss X X d ≤ 21 := by
      have := shift_control hp hx (by omega) (by omega) h d (by omega)
      omega
    have hd₀ := h₅ d hd
    have hcon := slow_bound hp hodd hb hx hy he h hpeak hmax hd
      (show 3 ≤ loss B B d by omega) hs hg (j := 1) (by decide) (by omega)
      (by decide) (by omega)
    omega
  push Not at h₁₅
  obtain ⟨d,hd,hd'⟩ := bounded_direction hp hn' hx hy he h hbig
  have hg : Expansion B 1 8 := by
    intro Q hq
    have h₁ := growth_of_no_direction hp hb (Q := Q) (t := 6) (by omega)
      (fun v hv => h₁₅ v hv)
    omega
  have hs : loss X X d ≤ 751 := by
    have := shift_control hp hx (by omega) (by omega) h d (by omega)
    omega
  have hd₀ := h₁₅ d hd
  have hcon := slow_bound hp hodd hb hx hy he h hpeak hmax hd
    (show 8 ≤ loss B B d by omega) hs hg (j := 1) (by decide) (by omega)
    (by decide) (by omega)
  omega

/--
Both the number of rows and the size of the smaller of the two opposing sets are bounded in any
counterexample.
-/
theorem absolute_obstruction (hp : p.Prime) (ho : Obstruction A B T) :
    9 ≤ B.card ∧ B.card ≤ min A.card T.card ∧ min A.card T.card < 4096 := by
  have ⟨_,hb,hs,hcap,he,h⟩ := ho
  have hn : 9 ≤ B.card := by
    by_contra! hlt
    obtain ⟨f,hf,hbad⟩ := failure_of_obstruction hp ho
    exact hbad (at_most_eight_rows hp hb hs hcap hf (by omega))
  refine ⟨hn,by omega,?_⟩
  by_contra! hlarge
  by_cases hm : A.card ≤ T.card
  · exact no_large_side hp ho (by omega) hs hm (by omega) h (by omega)
  · exact no_large_side hp ho (by omega) (X := -T) (Y := -A)
      (by rw [card_neg]; omega) (by rw [card_neg,card_neg]; omega)
      (by rw [card_neg,card_neg]; omega) (avoids_dual h) (by rw [card_neg]; omega)

/-- Conjecture 1.13 holds when there are at least 4096 rows. -/
theorem many_rows_bound (hp : p.Prime) (hs : B.card ≤ A.card)
    (hcap : A.card + 2*B.card ≤ p) (hn : 4096 ≤ B.card) : LowerBound A B f := by
  by_contra hbad
  obtain ⟨T,ht⟩ := obstruction_of_failure hp
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) hs hcap hbad
  have ⟨_,hmin,hsmall⟩ := absolute_obstruction hp ht
  omega

theorem absolute_bound (hp : p.Prime) (hb : B.Nonempty) (hs : B.card ≤ A.card)
    (hcap : A.card + 2*B.card ≤ p)
    (h : 4096 ≤ min A.card (p+4-A.card-B.card)) : LowerBound A B f := by
  by_contra hbad
  obtain ⟨T,ht⟩ := obstruction_of_failure hp (card_pos.mp (by omega)) hb hs hcap hbad
  have hsmall := (absolute_obstruction hp ht).2.2
  have he := ht.2.2.2.2.1
  omega

end Ouyang
