module

public import Ouyang.Aligned

/-! Büyük bir engel varsa satır kümesinin çok az parçası olan bir yönü vardır. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p x y n c m : ℕ} {B X Y : Finset (ZMod p)}

private theorem peak_fraction (hx : n ≤ x) (hy : x ≤ y) (hbal : 2*y ≤ 3*x)
    (hsize : 4 ≤ x) (he : x+y+n=p+4) (havg : x*y+n*c ≤ n+p*c) :
    3*x+2*y ≤ 10*c := by
  by_contra! hlt
  have hle := Nat.mul_le_mul_left (x+y-4) (show 10*c ≤ 3*x+2*y by omega)
  have hsub := Nat.sub_add_cancel (show 4 ≤ x+y by omega)
  have hrel : x+y-4+n = p := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hy
  have hgap := Nat.mul_le_mul_left a hbal
  nlinarith only [hx,hy,hsize,havg,hle,hgap,congrArg (fun z => c*z) hrel,
    congrArg (fun z => (3*x+2*y)*z) hsub,congrArg (fun z => z*(3*x-0)) ha,
    congrArg (fun z => z*y) ha,congrArg (fun z => z*x) ha]

private theorem peak_count (hx : n ≤ x) (hy : x ≤ y) (hsize : 70 ≤ x)
    (he : x+y+n=p+4) (hfrac : 3*x+2*y ≤ 10*c)
    (hm : c*c ≤ c+n+(p-n-1)*m) :
    2 ≤ m ∧ x+y+28*(m-1)+n > 2*p := by
  suffices h : 2*x+y+20 < 28*m by omega
  by_contra! hbad
  let a := y-x
  have ha : x+a=y := by unfold a;omega
  have hc : 5*x+2*a ≤ 10*c := by omega
  have hw : 5*x+2*a-10 ≤ 10*(c-1) := by omega
  have hsq := Nat.mul_le_mul hc hw
  have hsc := Nat.sub_add_cancel (show 10 ≤ 5*x+2*a by omega)
  have hcc := Nat.sub_add_cancel (show 1 ≤ c by omega)
  have hle := Nat.mul_le_mul_left (p-n-1) (show 28*m ≤ 3*x+a+20 by omega)
  have hp : p-n-1+5=2*x+a := by omega
  have hx' := Nat.mul_le_mul_right x hsize
  have hpos : 0 ≤ x*a := Nat.zero_le _
  nlinarith only [hm,hx,hsize,hsq,hle,hx',hpos,Nat.zero_le a,Nat.zero_le (a*a),
    congrArg (fun z => (5*x+2*a)*z) hsc,congrArg (fun z => c*z) hcc,
    congrArg (fun z => z*(3*x+a+20)) hp]

theorem aligned_contradiction (hp : p.Prime) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4)
    (h : Avoids X B Y) (hsize : 70 ≤ X.card) (hbal : 2*Y.card ≤ 3*X.card)
    (hg : PairGrowth B 24) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z,_,hz⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let Z := X.filter fun a => a+z ∈ Y
  have hmax (u) : hits X Y u ≤ Z.card := hz _ (mem_univ _)
  have havg := max_hits_bound (r := 1) h hmax
  rw [mul_one] at havg
  have hfrac := peak_fraction hx hy hbal (by omega) he havg
  have hz' : 1 < hits X Y z := show 1 < Z.card by omega
  obtain ⟨d,hd,hd'⟩ := repeat_peak h hz' (Z := Z) rfl
  let C := Z.filter fun x => x+d ∈ Z
  have hm : Z.card*Z.card ≤ Z.card+B.card+(p-B.card-1)*C.card := hd'
  obtain ⟨h₁,h₂⟩ := peak_count hx hy hsize he hfrac hm
  have hC (a) (ha : a ∈ C) :
      a ∈ X ∧ a+z ∈ Y ∧ a+d ∈ X ∧ a+(d+z) ∈ Y := by
    obtain ⟨hz,hz'⟩ := mem_filter.mp ha
    obtain ⟨hx,hy⟩ := mem_filter.mp hz
    obtain ⟨hx',hy'⟩ := mem_filter.mp hz'
    exact ⟨hx,hy,hx',by rwa [← add_assoc]⟩
  have hX : Twice C X :=
    ⟨0,d,hd.symm,fun a ha => by simpa using (hC a ha).1,fun a ha => (hC a ha).2.2.1⟩
  have hY : Twice C Y :=
    ⟨z,d+z,fun h => hd (by simpa using h.symm),fun a ha => (hC a ha).2.1,
      fun a ha => (hC a ha).2.2.2⟩
  have hcost := cost_numeric h₁ he (strong_cost h h₁ hX hY (t := 23) hg)
  have hsave := overlap_saving h hd hC
  omega

theorem short_direction (hp : p.Prime) (hn : 9 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card) (he : X.card+Y.card+B.card=p+4)
    (h : Avoids X B Y) (hsize : 70 ≤ X.card) :
    ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 29 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hbad
  have hg := scaled_growth hp (show B.Nonempty from card_pos.mp (by omega)) (by omega)
    (le_refl 23) (fun d hd => hbad d hd)
  by_cases hbal : 2*Y.card ≤ 3*X.card
  · exact aligned_contradiction hp hn hx hy he h hsize hbal hg
  obtain ⟨d,hd,hs⟩ := half_shift hp (by omega) hx he h
  have hhigh := upper_high hx (by omega) he h (by omega)
  let b := (3*X.card+4)/5
  let s := loss X X d
  have hb : 3*X.card ≤ 5*b := by unfold b;omega
  have hlow : 25 ≤ loss B B d := by have := hbad d hd;omega
  have hcost := high_constraint hp hn hx hy he h hg.expand (by decide) hlow
    (show loss X X d ≤ s from le_rfl) (b := b) hhigh
    (by unfold s;omega) (by unfold b;omega)
  have h₁ : 2*X.card ≤ 25*(b-(1+s)) := by unfold s;omega
  have h₂ : X.card ≤ 2*(X.card-s) := by unfold s;omega
  have := Nat.mul_le_mul h₁ h₂
  nlinarith only [this,hcost,Nat.mul_le_mul_right X.card hx,
    Nat.zero_le ((X.card-B.card)*X.card),Nat.zero_le X.card]

end Ouyang
