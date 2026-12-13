module

public import Ouyang.HighFour

/-! Tepedeki kesişimi ikinci kez kullanan ötelemeler. -/
public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} [NeZero p] {X Y B C Z : Finset (ZMod p)} {z d : ZMod p}

theorem repeat_peak (h : Avoids X B Y) (hz : 1 < hits X Y z)
    (hZ : Z = X.filter fun a => a+z ∈ Y) :
    ∃ d : ZMod p, d ≠ 0 ∧
      Z.card * Z.card ≤ Z.card + B.card + (p-B.card-1)*hits Z Z d := by
  have hz' : z ∉ B := fun h₁ => hz.not_ge (h z h₁)
  let R := shifted B (-z)
  have h₀ : (0 : ZMod p) ∉ R := by
    intro hm
    obtain ⟨b,hb,hbz⟩ := mem_image.mp hm
    have := sub_eq_zero.mp (show b-z=0 by rwa [sub_eq_add_neg])
    exact hz' (this ▸ hb)
  have hr : R.card=B.card := shifted_card _ _
  have hne : ((univ : Finset (ZMod p)).erase 0).Nonempty := by
    have h₁ : 1 < Z.card := by rw [hZ];exact hz
    have h₂ := card_le_univ Z
    rw [ZMod.card] at h₂
    apply card_pos.mp
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    omega
  obtain ⟨d,hd,hmax⟩ := exists_max_image _ (hits Z Z) hne
  refine ⟨d,(mem_erase.mp hd).1,?_⟩
  have low (u) (hu : u ∈ R) : hits Z Z u ≤ 1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    apply le_trans _ (h _ hb)
    apply card_le_card
    intro a ha
    obtain ⟨ha,hb'⟩ := mem_filter.mp ha
    rw [hZ] at ha hb'
    refine mem_filter.mpr ⟨(mem_filter.mp ha).1,?_⟩
    simpa [add_assoc] using (mem_filter.mp hb').2
  have hlo : (∑ u ∈ R, hits Z Z u) ≤ B.card := by simpa [hr] using sum_le_sum low
  have hdis (u) (hu : u ∈ (insert 0 R)ᶜ) : hits Z Z u ≤ hits Z Z d :=
    hmax u (mem_erase.mpr ⟨fun he => mem_compl.mp hu (he ▸ mem_insert_self _ _),mem_univ _⟩)
  have hcnt : (insert 0 R)ᶜ.card = p-B.card-1 := by
    rw [card_compl,card_insert_of_notMem h₀,hr,ZMod.card];omega
  have hhi : (∑ u ∈ (insert 0 R)ᶜ, hits Z Z u) ≤ (p-B.card-1)*hits Z Z d := by
    simpa only [sum_const,smul_eq_mul,hcnt] using sum_le_sum hdis
  rw [← hits_sum,← sum_add_sum_compl (insert 0 R),sum_insert h₀,hits_zero]
  omega

/-- Bir satırın iki fark kümesinde aynı anda görünmesi iki ayrı isabet gerektirir. -/
theorem overlap_saving (h : Avoids X B Y) (hd : d ≠ 0)
    (hC : ∀ a ∈ C, a ∈ X ∧ a+z ∈ Y ∧ a+d ∈ X ∧ a+(d+z) ∈ Y) :
    (X-C).card + (Y-C).card + B.card ≤ 2*p := by
  let U := B.filter fun b => b ∈ Y-C
  have huniq (b) (hb : b ∈ B) (a a' : ZMod p) (ha : a ∈ X) (ha' : a' ∈ X)
      (hy : a+b ∈ Y) (hy' : a'+b ∈ Y) : a = a' :=
    card_le_one.mp (h b hb) a (mem_filter.mpr ⟨ha,hy⟩) a' (mem_filter.mpr ⟨ha',hy'⟩)
  have hle : U.card ≤ (X-C)ᶜ.card := by
    apply card_le_card_of_injOn (fun b => z-b)
    · intro b hb
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨y,hy,a,ha,hya⟩ := mem_sub.mp hb'
      apply mem_compl.mpr
      intro hm
      obtain ⟨x,hx,c,hc,hxc⟩ := mem_sub.mp hm
      change x-c=z-b at hxc
      have h₁ := hC a ha
      have h₂ := hC c hc
      have h₃ : a+b ∈ Y := by rw [← hya,add_sub_cancel];exact hy
      have he : x+b = c+z := by
        calc
          _ = (x-c)+b+c := by abel
          _ = _ := by rw [hxc];abel
      have he' := huniq b hb a x h₁.1 hx h₃ (by rw [he];exact h₂.2.1)
      have hy' : a+d+b ∈ Y := by
        rw [he',show x+d+b = x+b+d by abel,he,show c+z+d = c+(d+z) by abel]
        exact h₂.2.2.2
      have := huniq b hb (a+d) a h₁.2.2.1 h₁.1 hy' h₃
      exact hd (by simpa using this)
    · exact fun _ _ _ _ h => sub_right_inj.mp h
  have hle' : (B \ U).card ≤ (Y-C)ᶜ.card := by
    apply card_le_card
    intro b hb
    have hh := mem_sdiff.mp hb
    exact mem_compl.mpr fun hm => hh.2 (mem_filter.mpr ⟨hh.1,hm⟩)
  have := card_sdiff_add_card_eq_card (show U ⊆ B from filter_subset _ _)
  have h₁ := card_compl_add_card (X-C)
  have h₂ := card_compl_add_card (Y-C)
  rw [ZMod.card] at h₁ h₂
  omega

theorem strong_cost (h : Avoids X B Y)
    (hm : 2 ≤ C.card) (hx : Twice C X) (hy : Twice C Y)
    {t : ℕ} (hg : PairGrowth B (t+1)) :
    C.card * X.card + C.card * Y.card + (C.card-1) * (B.card+t+1) ≤
      (C.card-1) * p + (X-C).card + (Y-C).card := by
  let I := Ico 2 (C.card+1)
  have hstep (i) (hi : i ∈ I) : (atLeast C X i).card +
      (atLeast C Y (C.card+2-i)).card + (B.card+t+1) ≤ p := by
    have hi' := mem_Ico.mp hi
    have hu := hx.many (show i ≤ C.card by omega)
    have hv := hy.many (show C.card+2-i ≤ C.card by omega)
    have hdis := opposite_layers (C := C) h (show C.card+2 ≤ i+(C.card+2-i) by omega)
    have hle := card_le_univ ((B + atLeast C X i) ∪ atLeast C Y (C.card+2-i))
    rw [card_union_of_disjoint hdis,ZMod.card] at hle
    have hlow := hg _ hu
    omega
  have hsum := sum_le_sum hstep
  have hi : I.card = C.card - 1 := by unfold I; rw [Nat.card_Ico]; omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hi] at hsum
  have hrev : (∑ i ∈ I, (atLeast C Y (C.card+2-i)).card) =
      ∑ i ∈ I, (atLeast C Y i).card := by
    unfold I
    rw [sum_Ico_reflect (fun j => (atLeast C Y j).card) 2
      (show C.card+1 ≤ C.card+2+1 by omega),
      show C.card+2+1-(C.card+1) = 2 by omega,show C.card+2+1-2 = C.card+1 by omega]
  rw [hrev] at hsum
  have h₁ := atLeast_total (show 1 ≤ C.card by omega) X
  have h₂ := atLeast_total (show 1 ≤ C.card by omega) Y
  unfold I at hsum
  omega

end Ouyang
