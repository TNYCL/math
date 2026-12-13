module

public import Ouyang.ShortDirection

/-! The smaller side has at most 96 elements. Only finitely many primes remain. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p x n k s : ℕ} {A B T X Y : Finset (ZMod p)} {d : ZMod p}

private theorem second_step [NeZero p] (hp : p.Prime) (ho : Obstruction A B T)
    (hn : 9 ≤ B.card) (h : Avoids X B Y) (hd : d ≠ 0) (hs : loss X X d ≤ 9) :
    B.card+5 ≤ (below (hits X Y) 19).card := by
  have hcap := ho.2.2.2.1
  have hodd : 2 < p := by omega
  let V := B+({0,d,-d} : Finset (ZMod p))
  have hcard : B.card+4 ≤ V.card := by
    have hg := strong_growth hp ho (by omega) (Q := {0,d,-d}) (by rw [three_steps hp hodd hd])
    rw [three_steps hp hodd hd] at hg
    unfold V
    omega
  have hlow (u) (hu : u ∈ V) : hits X Y u ≤ 10 := by
    obtain ⟨b,hb,v,hv,rfl⟩ := mem_add.mp hu
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|hv
    · rw [add_zero];exact (h b hb).trans (by decide)
    · exact (hits_gradual hs Y b _ hv).trans (by have : hits X Y b ≤ 1 := h b hb;omega)
  have := gradual_growth hp hodd hd (card_pos.mp (by omega : 0 < V.card)) hlow (hits_gradual hs Y) 1
  norm_num at this
  omega

private theorem twin_numeric {b c w₁ w₂ : ℕ} (hx : 97 ≤ x)
    (hn : n ≤ x) (hb : b=(x+1)/2) (hc : x+2 ≤ 2*c)
    (h₁ : (b-10)*(x-9) ≤ w₁) (h₂ : (b-19)*(x-18) ≤ w₂)
    (h : 2*w₁+w₂+x+4*c+(x-n)*c ≤ n*x) : False := by
  have h₃ := Nat.mul_le_mul_right x hn
  have h₄ := Nat.zero_le ((x-n)*c)
  by_cases hh : x=97
  · subst x
    rw [hb] at h₁ h₂
    norm_num at h₁ h₂
    omega
  have h₉ : 98 ≤ x := by omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h₉
  have h₁₀ : 108*x < x*x+1044 := by rw [hr];nlinarith
  have he₁ := Nat.mul_le_mul_left (x-9) (show x ≤ 2*(b-10)+20 by omega)
  have he₂ := Nat.mul_le_mul_left (x-18) (show x ≤ 2*(b-19)+38 by omega)
  nlinarith only [he₁,he₂,h₁,h₂,h,h₃,h₄,hc,h₁₀,
    show x-9+9=x by omega,show x-18+18=x by omega,
    congrArg (fun t => t*x) (show x-9+9=x by omega),
    congrArg (fun t => t*x) (show x-18+18=x by omega)]

private theorem high_numeric {b : ℕ} (hx : 97 ≤ x) (hn : n ≤ x) (hb : b=(x+1)/2)
    (h : 2*k*((b-(1+s))*(x-s))+6*x+(x-n)*x < 2*n*x)
    (hk : (k=2 ∧ s=9 ∧ n ≤ 64) ∨ (k=3 ∧ s=10) ∨ (k=4 ∧ s=18) ∨
      (k=8 ∧ s=26) ∨ (k=16 ∧ s=35)) : False := by
  have hs : s ≤ 35 := by omega
  have hstep : k*((x-2-2*s)*(x-s))+6*x+(x-n)*x < 2*n*x := by
    have hle := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (x-s)
      (show x-2-2*s ≤ 2*(b-(1+s)) by omega))
    nlinarith only [hle,h]
  have hnx := Nat.mul_le_mul_right x hn
  have hgap := congrArg (fun t => t*x) (Nat.sub_add_cancel hn)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hx
  rcases hk with ⟨rfl,rfl,hl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have := Nat.mul_le_mul_right (97+v) hl
    rw [show 97+v-2-2*9=77+v by omega,show 97+v-9=88+v by omega] at hstep
    nlinarith only [hstep,hgap,this,Nat.zero_le v,Nat.zero_le (v*v)]
  · rw [show 97+v-2-2*10=75+v by omega,show 97+v-10=87+v by omega] at hstep
    nlinarith only [hstep,hgap,hnx,Nat.zero_le v,Nat.zero_le (v*v)]
  · rw [show 97+v-2-2*18=59+v by omega,show 97+v-18=79+v by omega] at hstep
    nlinarith only [hstep,hgap,hnx,Nat.zero_le v,Nat.zero_le (v*v)]
  · rw [show 97+v-2-2*26=43+v by omega,show 97+v-26=71+v by omega] at hstep
    nlinarith only [hstep,hgap,hnx,Nat.zero_le v,Nat.zero_le (v*v)]
  · rw [show 97+v-2-2*35=25+v by omega,show 97+v-35=62+v by omega] at hstep
    nlinarith only [hstep,hgap,hnx,Nat.zero_le v,Nat.zero_le (v*v)]

theorem tiny_loss_bound [NeZero p] (hp : p.Prime) (ho : Obstruction A B T)
    (hn : 65 ≤ B.card) (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hd : d ≠ 0) (hl : 2 ≤ loss B B d) (hs : loss X X d ≤ 9) : X.card ≤ 96 := by
  by_contra! hbig
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let c := hits X Y z
  let b := (X.card+1)/2
  have hmax (u) : hits X Y u ≤ c := hz _ (mem_univ _)
  have hcx : c ≤ X.card := hits_le _ _ _
  let R := atLeast X Y b
  have hr : 4 ≤ R.card := half_high hx hy he h (by omega)
  have hr' (v) (hv : v ∈ R) : b ≤ hits X Y v := mem_atLeast.mp hv
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < R.card by omega)
  have hbc := (hr' u hu).trans (hmax u)
  let P := shifted B d \ B
  have hp₁ : 2 ≤ P.card := hl
  have hp₂ : P ⊆ Bᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hp₃ (v) (hv : v ∈ P) : hits X Y v ≤ 1+9 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    exact (hits_shift X Y w d).1.trans (Nat.add_le_add (h w hw) hs)
  have hb : 19 ≤ b := by unfold b;omega
  have hr₂ : R ⊆ Bᶜ := by
    intro v hv
    exact mem_compl.mpr fun hmem => by have : hits X Y v ≤ 1 := h v hmem;have := hr' v hv;omega
  have hm := twin_bonus hp ho hn hx hy he h (by omega : 1 < c) ⟨z,rfl⟩ hmax
    P R (by decide : 1+9 ≤ 19) hp₁ hp₂ hp₃ (second_step hp ho (by omega) h hd hs) hr hr₂ hr'
  have havg := max_hits_bound (r := 1) h hmax
  rw [mul_one] at havg
  have hhalf := maximum_bound (by omega) hx hy he havg
  exact twin_numeric hbig hx rfl hhalf (high_gap (s := 9) hcx hbc (by omega))
    (high_gap (s := 18) hcx hbc (by omega)) hm

theorem ninety_six_side (hp : p.Prime) (ho : Obstruction A B T) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) : X.card ≤ 96 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hbig
  have hlin := linear_side hp (by omega) hx hy he h
  obtain ⟨d₀,hd₀,hu⟩ := short_direction hp hn hx hy he h (by omega)
  let S := (univ : Finset (ZMod p)).erase 0
  have hm₀ : d₀ ∈ S := mem_erase.mpr ⟨hd₀,mem_univ _⟩
  obtain ⟨d,hd,hmin⟩ := exists_min_image S (loss B B) ⟨_,hm₀⟩
  have hd' := (mem_erase.mp hd).1
  have hmin' (u : ZMod p) (hu : u ≠ 0) : loss B B d ≤ loss B B u :=
    hmin u (mem_erase.mpr ⟨hu,mem_univ _⟩)
  have hr := hmin' _ hd₀
  have hs := shift_control hp hx (by omega) (by omega) h d (by omega)
  have hhigh := half_high hx hy he h (by omega)
  have step {k s q : ℕ} (hg : Expansion B q k) (hq : q ≤ 3)
      (hl : k ≤ loss B B d) (hstep : loss X X d ≤ s) (hs' : s ≤ 35) :
      2*k*(((X.card+1)/2-(1+s))*(X.card-s))+6*X.card+(X.card-B.card)*X.card <
        2*B.card*X.card :=
    high_constraint hp hn hx hy he h hg hq hl hstep hhigh (by omega) (by omega)
  by_cases hr₁ : loss B B d ≤ 3
  · have hlo : 2 ≤ loss B B d := by
      by_contra! hh
      exact no_run_obstruction hp ho (Or.inr ⟨hd',by omega⟩)
    by_cases hn' : 65 ≤ B.card
    · exact hbig.not_ge (tiny_loss_bound hp ho hn' hx hy he h hd' hlo (by omega))
    have hg : Expansion B 3 2 := by
      intro Q hq
      have := strong_growth hp ho (by omega) hq
      omega
    exact high_numeric hbig hx rfl (step (s := 9) hg (by decide) hlo (by omega) (by decide))
      (.inl ⟨rfl,rfl,by omega⟩)
  by_cases hr₂ : loss B B d ≤ 4
  · have hg := exact_three hp ho.2.1 (by omega) (fun u hu => by have := hmin' _ hu;omega)
    exact high_numeric hbig hx rfl (step (s := 10) hg.expand (by decide) (by omega)
      (by omega) (by decide)) (.inr (.inl ⟨rfl,rfl⟩))
  by_cases hr₃ : loss B B d ≤ 12
  · have hg := exact_four hp ho.2.1 (by omega) (fun u hu => by have := hmin' _ hu;omega)
    exact high_numeric hbig hx rfl (step (s := 18) hg.expand (by decide) (by omega)
      (by omega) (by decide)) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  by_cases hr₄ : loss B B d ≤ 20
  · have hg := scaled_growth hp ho.2.1 (by omega) (by decide : 6 ≤ 23)
      (fun u hu => by have := hmin' _ hu;omega)
    exact high_numeric hbig hx rfl (step (s := 26) hg.expand (by decide) (by omega)
      (by omega) (by decide)) (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
  have hg := scaled_growth hp ho.2.1 (by omega) (by decide : 14 ≤ 23)
    (fun u hu => by have := hmin' _ hu;omega)
  exact high_numeric hbig hx rfl (step (s := 35) hg.expand (by decide) (by omega)
    (by omega) (by decide)) (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))

theorem ninety_six_obstruction (hp : p.Prime) (ho : Obstruction A B T) :
    9 ≤ B.card ∧ B.card ≤ min A.card T.card ∧ min A.card T.card ≤ 96 := by
  have ⟨hn,hx,_⟩ := absolute_obstruction hp ho
  have ⟨_,_,_,_,he,h⟩ := ho
  refine ⟨hn,hx,?_⟩
  rcases le_total A.card T.card with ht|ht
  · have := ninety_six_side hp ho hn (by omega) ht (by omega) h
    omega
  · have ht' := ninety_six_side hp ho hn (by rw [card_neg];omega)
      (by rw [card_neg,card_neg];omega) (by rw [card_neg,card_neg];omega) (avoids_dual h)
    rw [card_neg] at ht'
    omega

theorem ninety_seven_rows (hp : p.Prime) (hn : 97 ≤ B.card)
    (hx : B.card ≤ A.card) (hc : A.card+2*B.card ≤ p) (f : ZMod p → ZMod p) :
    LowerBound A B f := by
  by_contra hbad
  obtain ⟨T,ht⟩ := obstruction_of_failure hp
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) hx hc hbad
  have ⟨_,hu,hv⟩ := ninety_six_obstruction hp ht
  omega

end Ouyang
