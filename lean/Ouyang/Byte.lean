module

public import Ouyang.Numeric

/-! An eight-bit upper bound on the prime in a counterexample. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

theorem least_loss [NeZero p] (B : Finset (ZMod p)) (hn : 2 ≤ B.card) :
    ∃ d : ZMod p, d ≠ 0 ∧ loss B B d < B.card ∧
      ∀ u : ZMod p, u ≠ 0 → loss B B d ≤ loss B B u := by
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp hn
  have hm : a-b ∈ (univ : Finset (ZMod p)).erase 0 :=
    mem_erase.mpr ⟨sub_ne_zero.mpr hne,mem_univ _⟩
  obtain ⟨d,hd,hmin⟩ := exists_min_image _ (loss B B) ⟨_,hm⟩
  have hh : 0 < hits B B (a-b) :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,by rwa [add_sub_cancel]⟩⟩
  have := hits_loss B B (a-b)
  exact ⟨d,(mem_erase.mp hd).1,(hmin _ hm).trans_lt (by omega),
    fun u hu => hmin u (mem_erase.mpr ⟨hu,mem_univ _⟩)⟩

theorem low_direction_cost (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hr : loss B B d ≤ 3) (hbig : 257 ≤ p) :
    loss X X d ≤ if X.card ≤ 64 then 7 else 9 := by
  split
  · rename_i hsmall
    have hh := wide_shift (d := d) hp hn hx he h (by omega) (by omega)
    by_contra! hlt
    have hle := Nat.mul_le_mul_right (X.card+loss X X d+2)
      (show 9+loss B B d ≤ 4+loss X X d by omega)
    nlinarith only [hh,hle,hx,Nat.zero_le (loss B B d),Nat.zero_le (loss X X d)]
  · have := shift_control hp hx (by omega) (by omega) h d (by omega)
    omega

set_option maxHeartbeats 900000 in
theorem byte_side (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) : p < 257 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hbig
  have hu := ninety_six_side hp ho hn hx hy he h
  have hl : 22 ≤ X.card := by
    have hq := quadratic_side hp ho hn hx hy he h (by omega)
    by_contra! hlt
    have := Nat.mul_le_mul_right X.card (show X.card ≤ 21 by omega)
    omega
  obtain ⟨d,hd,hd',hmin⟩ := least_loss B (by omega)
  obtain ⟨e,he₀,_,hmin'⟩ := least_loss X (by omega)
  have hhalf : 2*loss X X e ≤ X.card := by
    obtain ⟨f,hf,hf'⟩ := half_shift hp (by omega) hx he h
    have := hmin' _ hf
    omega
  have hs := (hmin' _ hd).trans (shift_control hp hx (by omega) (by omega) h d hd')
  have hr := hmin _ he₀
  have htab := all_trials hl hu
  simp only [allTrials,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at htab
  obtain ⟨⟨⟨⟨⟨⟨⟨h₂,ht⟩,h₃⟩,h₄⟩,h₅⟩,h₈⟩,h₁₄⟩,h₁₉⟩ := htab
  by_cases hr₃ : loss B B d ≤ 3
  · have hlo : 2 ≤ loss B B d := by
      by_contra! hh
      exact no_run_obstruction hp ho (Or.inr ⟨hd,by omega⟩)
    by_cases hn' : 65 ≤ B.card
    · have ht' := ht.resolve_left (by omega)
      exact cost_conflict h (show max X.card (261-X.card-X.card) ≤ Y.card by omega) he hx ht'
        (fun _ => twin_charge hp ho hn' hx hy he h hd hlo hr₃)
    have hg : Expansion B 3 2 := by
      intro Q hq
      have := strong_growth hp ho (by omega) hq
      omega
    exact test_direction hp hn hx hy he h hbig (by omega : B.card ≤ min 64 X.card) h₂
      hg (by decide) hlo (low_direction_cost hp hn hx hy he h hr₃ hbig)
  have hb := ho.2.1
  by_cases hr₄ : loss B B d ≤ 4
  · have hg := exact_three hp hb (by omega) (fun u hv => by have := hmin _ hv;omega)
    exact test_direction (d := e) hp hn hx hy he h hbig hx h₃ hg.expand (by decide)
      (by omega) (by omega)
  by_cases hr₉ : loss B B d ≤ 9
  · have hg := exact_four hp hb (by omega) (fun u hv => by have := hmin _ hv;omega)
    exact test_direction (d := e) hp hn hx hy he h hbig hx h₄ hg.expand (by decide)
      (by omega) (by omega)
  by_cases hr₁₂ : loss B B d ≤ 12
  · have hg := scaled_growth hp hb (by omega) (by decide : 3 ≤ 23)
      (fun u hv => by have := hmin _ hv;omega)
    exact test_direction (d := e) hp hn hx hy he h hbig hx h₅ hg.expand (by decide)
      (by omega) (by omega)
  by_cases hr₁₈ : loss B B d ≤ 18
  · have hg := scaled_growth hp hb (by omega) (by decide : 6 ≤ 23)
      (fun u hv => by have := hmin _ hv;omega)
    exact test_direction (d := e) hp hn hx hy he h hbig hx h₈ hg.expand (by decide)
      (by omega) (by omega)
  by_cases hr₂₃ : loss B B d ≤ 23
  · have hg := scaled_growth hp hb (by omega) (by decide : 12 ≤ 23)
      (fun u hv => by have := hmin _ hv;omega)
    exact test_direction (d := e) hp hn hx hy he h hbig hx h₁₄ hg.expand (by decide)
      (by omega) (by omega)
  have h35 : loss X X e ≤ 35 := by
    by_cases h70 : 70 ≤ X.card
    · obtain ⟨u,hu,hr'⟩ := short_direction hp hn hx hy he h h70
      have := hmin _ hu
      omega
    omega
  have hg := scaled_growth hp hb (by omega) (by decide : 17 ≤ 23)
    (fun u hv => by have := hmin _ hv;omega)
  exact test_direction (d := e) hp hn hx hy he h hbig hx h₁₉ hg.expand (by decide)
    (by omega) (by omega)

set_option maxRecDepth 8192 in
theorem byte_prime (hp : p.Prime) (ho : Obstruction A B T) : p ≤ 251 := by
  have ⟨hn,hx,_⟩ := ninety_six_obstruction hp ho
  have ⟨_,_,_,_,he,h⟩ := ho
  have hl : p < 257 := by
    rcases le_total A.card T.card with ht|ht
    · exact byte_side hp ho hn (by omega) ht (by omega) h
    · exact byte_side hp ho hn (by rw [card_neg];omega)
        (by rw [card_neg,card_neg];omega) (by rw [card_neg,card_neg];omega) (avoids_dual h)
  by_contra! hlt
  have h : p=252 ∨ p=253 ∨ p=254 ∨ p=255 ∨ p=256 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> revert hp <;> decide +kernel

theorem byte_bound (hp : p.Prime) (hbig : 251 < p) (A B : Finset (ZMod p))
    (f : ZMod p → ZMod p) (hb : B.Nonempty) (hx : B.card ≤ A.card)
    (hcap : A.card+2*B.card ≤ p) : LowerBound A B f := by
  by_contra hbad
  obtain ⟨T,ho⟩ := obstruction_of_failure hp (card_pos.mp (hb.card_pos.trans_le hx)) hb hx hcap hbad
  exact hbig.not_ge (byte_prime hp ho)

end Ouyang
