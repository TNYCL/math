module

public import Ouyang.SixteenBits
public import Ouyang.DirectionBox

/-! Count the distinct column values and sum values of forbidden cells together. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T : Finset (ZMod p)} {d : ZMod p}

/--
In a given direction the new columns and the sums that receive hits satisfy a joint bound.
-/
theorem endpoint_bound (hp : p.Prime) (hA : A.Nonempty) (hB : B.card < p)
    (h : Avoids A B T) (hd : d ≠ 0) :
    (A ∩ (T-B)).card + (T ∩ (A+B)).card ≤ B.card + loss B B d + loss T T d := by
  obtain ⟨f,hf,hf'⟩ := map_of_avoids hA h
  have hforced (b) (hb : b ∈ B) (a) (ha : a ∈ A) (ht : a+b ∈ T) : a = f b := by
    by_contra hne
    exact disjoint_left.mp hf' (mem_restricted.mpr ⟨b,hb,a,ha,hne,rfl⟩) ht
  let W := B.filter fun b => b-d ∈ B ∧ f (b-d)=f b
  let g (b : ZMod p) := f b+b
  have hleft : A ∩ (T-B) ⊆ (B \ W).image f := by
    intro a ha
    obtain ⟨ha,ht⟩ := mem_inter.mp ha
    obtain ⟨y,hy,b,hb,hba⟩ := mem_sub.mp ht
    have hfa : f b=a := (hforced b hb a ha (by rw [← hba,sub_add_cancel];exact hy)).symm
    let V := B.filter fun u => f u=a
    have hlt : V.card < p := (card_filter_le _ _).trans_lt hB
    obtain ⟨v,hv,_⟩ := run_cover hp hd hlt (b := b) (mem_filter.mpr ⟨hb,hfa⟩)
    obtain ⟨hv,hprev⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hva⟩ := mem_filter.mp hv
    refine mem_image.mpr ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,hva⟩
    intro hm
    obtain ⟨hvd,hfv⟩ := (mem_filter.mp hm).2
    exact hprev (mem_image.mpr ⟨v-d,mem_filter.mpr ⟨hvd,hfv.trans hva⟩,sub_add_cancel _ _⟩)
  have hright : T ∩ (A+B) ⊆ (T \ shifted T d) ∪ (B \ shifted B d).image g ∪ W.image g := by
    intro z hz
    obtain ⟨hz,hm⟩ := mem_inter.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hm
    have he := hforced b hb a ha hz
    have heq : g b=a+b := by unfold g;rw [← he]
    by_cases ht : a+b ∈ shifted T d
    · by_cases hbd : b ∈ shifted B d
      · obtain ⟨y,hy,hy'⟩ := mem_image.mp ht
        obtain ⟨u,hu,hu'⟩ := mem_image.mp hbd
        have hmem : b-d ∈ B := by rw [← hu',add_sub_cancel_right];exact hu
        have hz' : a+(b-d) ∈ T := by rw [← add_sub_assoc,← hy',add_sub_cancel_right];exact hy
        have hw : b ∈ W := mem_filter.mpr ⟨hb,hmem,(hforced _ hmem a ha hz').symm.trans he⟩
        exact mem_union_right _ (mem_image.mpr ⟨b,hw,heq⟩)
      · exact mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,hbd⟩,heq⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hz,ht⟩))
  have hl := (card_le_card hleft).trans card_image_le
  have hr := (card_le_card hright).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      card_image_le))
  have hsum := card_sdiff_add_card_eq_card (show W ⊆ B from filter_subset _ _)
  rw [loss_reverse,loss_reverse] at hr
  omega

theorem loss_neg_both (A : Finset (ZMod p)) (d : ZMod p) :
    loss (-A) (-A) d = loss A A d := by
  have he : shifted (-A) d \ (-A) = -(shifted A (-d) \ A) := by
    ext v
    simp only [mem_sdiff,shifted,mem_image,mem_neg]
    constructor
    · rintro ⟨⟨_,⟨a,ha,rfl⟩,rfl⟩,h⟩
      refine ⟨a + -d,⟨⟨a,ha,rfl⟩,?_⟩,by abel⟩
      exact fun hm => h ⟨_,hm,by abel⟩
    · rintro ⟨_,⟨⟨a,ha,rfl⟩,h⟩,rfl⟩
      refine ⟨⟨-a,⟨a,ha,rfl⟩,by abel⟩,?_⟩
      rintro ⟨b,hb,he⟩
      exact h (neg_inj.mp he ▸ hb)
  rw [loss,he,card_neg,←loss,loss_self_neg]

end Ouyang
