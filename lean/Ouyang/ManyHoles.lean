module

public import Ouyang.Endpoints

/-! Eliminate row sets with few holes. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p h L : ℕ} {A B T X Y : Finset (ZMod p)} {d u : ZMod p}

/-- The initial term lies in B. The final index is L and h bounds the number of holes. -/
def Within (B : Finset (ZMod p)) (u d : ZMod p) (L h : ℕ) : Prop :=
  d ≠ 0 ∧ u ∈ B ∧ L < p ∧ L+1 ≤ B.card+h ∧
  ∀ b ∈ B, ∃ i ≤ L, term u d i = b

theorem Within.loss_bound (hh : Within B u d L h) : loss B B d ≤ h+1 := by
  have ⟨_,_,_,he,hs⟩ := hh
  have hsub : (shifted B d ∪ B) ⊆ (range (L+2)).image (term u d) := by
    intro z hz
    rcases mem_union.mp hz with h₁|h₂
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h₁
      obtain ⟨i,hi,rfl⟩ := hs b hb
      exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),term_next _ _ _⟩
    · obtain ⟨i,hi,rfl⟩ := hs z h₂
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_range,← card_sdiff_add_card,← loss] at hle
  omega

/--
If adding the whole progression covers every residue, the first index representing a missing
sum is a hole and the corresponding column is the end of a run.
-/
theorem Within.missing (hp : p.Prime) (hh : Within B u d L h)
    (hno : ¬ Rectifiable X B) :
    Y.card ≤ (Y ∩ (X+B)).card + loss X X d*h := by
  let R := (range (L+1)).image (term u d)
  have ⟨hd,hu,hl,he,hs⟩ := hh
  have hsub : B ⊆ R := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := hs b hb
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have hr : (R \ B).card ≤ h := by
    have hi : R.card ≤ (range (L+1)).card := card_image_le
    rw [card_range] at hi
    rw [card_sdiff_of_subset hsub]
    omega
  have hfull (z : ZMod p) : ∃ i, i ≤ L ∧ z-term u d i ∈ X := by
    by_contra! hf
    apply hno
    refine rectifiable_of_cut hp hd hl hs ⟨z,?_⟩
    intro x hx i hi heq
    apply hf i hi.le
    rwa [← heq,add_sub_cancel_right]
  have hcover : Y \ (X+B) ⊆ (X \ shifted X (-d)) + (R \ B) := by
    intro z hz
    have hmiss := (mem_sdiff.mp hz).2
    let i := Nat.find (hfull z)
    have hi : i ≤ L ∧ z-term u d i ∈ X := Nat.find_spec (hfull z)
    have hnot : term u d i ∉ B :=
      fun hm => hmiss (mem_add.mpr ⟨_,hi.2,_,hm,sub_add_cancel _ _⟩)
    have hpos : 0 < i := by
      by_contra! he₀
      apply hnot
      simpa [Nat.eq_zero_of_le_zero he₀,term_start] using hu
    have hprev : z-term u d i ∉ shifted X (-d) := by
      intro hv
      obtain ⟨x,hx,hxz⟩ := mem_image.mp hv
      have hnew : z-term u d (i-1) ∈ X := by
        have ht : term u d i = term u d (i-1)+d := by
          rw [← term_next,Nat.sub_add_cancel hpos]
        rw [ht] at hxz
        have hEq : z-term u d (i-1) = x := by
          calc
            _ = (z-(term u d (i-1)+d))+d := by abel
            _ = x := by rw [← hxz];abel
        rwa [hEq]
      have hlower : i ≤ i-1 := Nat.find_min' (hfull z) ⟨by omega,hnew⟩
      omega
    have hmem : term u d i ∈ R := mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
    exact mem_add.mpr ⟨_,mem_sdiff.mpr ⟨hi.2,hprev⟩,_,mem_sdiff.mpr ⟨hmem,hnot⟩,
      sub_add_cancel _ _⟩
  have hle := ((card_le_card hcover).trans card_add_le).trans (Nat.mul_le_mul_left _ hr)
  rw [loss_reverse,loss_self_neg] at hle
  have := card_sdiff_add_card_inter Y (X+B)
  omega

theorem hole_budget (hp : p.Prime) (ho : Obstruction A B T)
    (hh : Within B u d L h) :
    A.card+T.card ≤ B.card+loss B B d+loss T T d+loss A A d*h+loss T T d*h := by
  have ⟨hn,_,_⟩ := absolute_obstruction hp ho
  have ⟨ha,_,hx,hcap,he,hav⟩ := ho
  have hel := endpoint_bound hp ha (by omega) hav hh.1
  have ht := hh.missing (X := A) (Y := T) hp
    (no_order hp (by omega) hx (by omega) hav)
  have ha' := hh.missing (X := -T) (Y := -A) hp
    (no_order hp (by omega) (by rw [card_neg];omega)
      (by rw [card_neg,card_neg];omega) (avoids_dual hav))
  have hneg : -A ∩ (-T+B) = -(A ∩ (T-B)) := by
    ext z
    simp only [mem_inter,mem_neg,mem_add,mem_sub]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,_,⟨t,ht,rfl⟩,b,hb,he⟩
      refine ⟨a,⟨ha,_,ht,_,hb,?_⟩,rfl⟩
      calc
        _ = -(-t+b) := by abel
        _ = a := by rw [he,neg_neg]
    · rintro ⟨_,⟨ha,t,ht,b,hb,rfl⟩,rfl⟩
      exact ⟨⟨_,ha,rfl⟩,-t,⟨t,ht,rfl⟩,b,hb,by abel⟩
  rw [hneg,card_neg,card_neg,loss_neg_both] at ha'
  omega

theorem few_holes_bound (hp : p.Prime) (ho : Obstruction A B T)
    (hh : Within B u d L h) : B.card ≤ 2*h*h+16*h+4 := by
  have h₀ := hh.loss_bound
  by_cases hs : B.card ≤ h+1
  · omega
  have ⟨ha,ht⟩ := obstruction_shift hp ho d (by omega)
  have h₁ := hole_budget hp ho hh
  have hx := ho.2.2.1
  have hcap := ho.2.2.2.1
  have he := ho.2.2.2.2.1
  have hle : B.card+4 ≤ T.card := by omega
  nlinarith [Nat.mul_le_mul_right h (show loss A A d ≤ h+7 by omega),
    Nat.mul_le_mul_right h (show loss T T d ≤ h+7 by omega)]

end Ouyang
