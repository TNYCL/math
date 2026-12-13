module

public import Ouyang.FastPeel

/-! At least four translates with large intersections and the resulting weight estimate. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p x y n q k b s : ℕ} {B X Y : Finset (ZMod p)} {d : ZMod p}

theorem high_count [NeZero p] (h : Avoids X B Y) (hb : 1 < b) (hx : b ≤ X.card)
    (hk : B.card + q*X.card + p*(b-1) <
      X.card*Y.card + (B.card+q)*(b-1)) :
    q+1 ≤ (atLeast X Y b).card := by
  let R := atLeast X Y b
  change q+1 ≤ R.card
  by_contra! hlt
  have hdis : Disjoint B R := disjoint_left.mpr fun u hu hv =>
    hb.not_ge ((mem_atLeast.mp hv).trans (h u hu))
  have hs : (∑ u ∈ B, hits X Y u) ≤ B.card := by
    simpa using sum_le_sum (s := B) (g := fun _ => 1) (show ∀ u ∈ B, hits X Y u ≤ 1 from h)
  have ht : (∑ u ∈ R, hits X Y u) ≤ R.card * X.card := by
    simpa using sum_le_sum (s := R) (fun u _ => hits_le X Y u)
  have hu : (∑ u ∈ (B ∪ R)ᶜ, hits X Y u) ≤ (B ∪ R)ᶜ.card * (b-1) := by
    have hu' (u) (hm : u ∈ (B ∪ R)ᶜ) : hits X Y u ≤ b-1 := by
      have hh : ¬ b ≤ hits X Y u := fun hh =>
        mem_compl.mp hm (mem_union_right _ (mem_atLeast.mpr hh))
      omega
    simpa using sum_le_sum (s := (B ∪ R)ᶜ) hu'
  have heq := hits_sum X Y
  rw [← sum_add_sum_compl (B ∪ R),sum_union hdis] at heq
  have he := card_compl_add_card (B ∪ R)
  rw [card_union_of_disjoint hdis,ZMod.card] at he
  have hq := Nat.sub_add_cancel (show R.card ≤ q by omega)
  have hsl : (q-R.card)*(b-1) ≤ (q-R.card)*X.card :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith only [hs,ht,hu,heq,hk,hsl,congrArg (fun t => t*(b-1)) he,
    congrArg (fun t => t*(b-1)) hq,congrArg (fun t => t*X.card) hq]

theorem half_high [NeZero p] (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y) (hbig : 9 ≤ X.card) :
    4 ≤ (atLeast X Y ((X.card+1)/2)).card := by
  let b := (X.card+1)/2
  apply high_count (q := 3) h (by omega) (by omega)
  have hm : 2*(b-1)+1 ≤ X.card := by unfold b;omega
  have hle := Nat.mul_le_mul_left (p-(B.card+3)) hm
  have hn := Nat.sub_add_cancel (show B.card+3 ≤ p by omega)
  nlinarith only [hle, hx, hy, hbig, he, hn, Nat.mul_le_mul_left X.card hy,
    congrArg (fun t => t*X.card) he,congrArg (fun t => t*(b-1)) hn,
    congrArg (fun t => t*X.card) hn]

theorem upper_high [NeZero p] (hx : B.card ≤ X.card)
    (hy : 3*X.card ≤ 2*Y.card) (he : X.card+Y.card+B.card=p+4)
    (h : Avoids X B Y) (hbig : 9 ≤ X.card) :
    4 ≤ (atLeast X Y ((3*X.card+4)/5)).card := by
  let b := (3*X.card+4)/5
  apply high_count (q := 3) h (by omega) (by omega)
  have hm : 5*(b-1) ≤ 3*X.card := by unfold b;omega
  have hle := Nat.mul_le_mul_left (p-(B.card+3)) hm
  have hn := Nat.sub_add_cancel (show B.card+3 ≤ p by omega)
  nlinarith only [hle, hx, hbig, he, hn, Nat.mul_le_mul_left X.card hy,
    congrArg (fun t => t*X.card) he,congrArg (fun t => t*(b-1)) hn,
    congrArg (fun t => t*X.card) hn]

theorem high_constraint [NeZero p] (hp : p.Prime) (hn : 9 ≤ B.card) (hx : B.card ≤ X.card)
    (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4) (h : Avoids X B Y)
    (hg : Expansion B q k) (hq : q ≤ 3) (hd : k ≤ loss B B d)
    (hs : loss X X d ≤ s) (hr : 4 ≤ (atLeast X Y b).card)
    (hsb : 1+s ≤ b) (hb₂ : 2 ≤ b) :
    2*k*((b-(1+s))*(X.card-s))+6*X.card+(X.card-B.card)*X.card <
      2*B.card*X.card := by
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
  have hp₁ : k ≤ P.card := hd
  have hp₂ : P ⊆ Bᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hp₃ (v) (hv : v ∈ P) : hits X Y v ≤ 1+s := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    exact (hits_shift X Y w d).1.trans (Nat.add_le_add (h w hw) hs)
  have hr₂ : R ⊆ Bᶜ := by
    intro v hv
    refine mem_compl.mpr fun hmem => ?_
    have h₁ : hits X Y v ≤ 1 := h v hmem
    have := hr' v hv
    omega
  have hm := bonus_bound hp (by omega) (card_pos.mp (by omega)) hx hy he h
    (by omega : 1 < c) ⟨z,rfl⟩ hmax hg P R hp₁ hp₂ hp₃
    (by omega) hr₂ hr'

  have havg := max_hits_bound (r := 1) h hmax
  rw [mul_one] at havg
  have hhalf := maximum_bound (by omega) hx hy he havg
  have hgap := Nat.mul_le_mul_left k (high_gap hcx hbc hsb)
  rw [Nat.mul_assoc 2 k, Nat.mul_assoc 2 B.card]
  have hlt := Nat.mul_le_mul_left (X.card-B.card) (show X.card ≤ 2*c by omega)
  nlinarith only [hm,hgap,hhalf,hlt]

end Ouyang
