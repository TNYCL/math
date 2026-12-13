module

public import Ouyang.Certificate

/-! İki yüksek kesişim ile genişletilmiş küçük değerler kümesinin birlikte kullanımı. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p s b c q k f j t : ℕ} [NeZero p] {X B Y : Finset (ZMod p)}

theorem split_sum (h : ∀ u ∈ B, hits X Y u ≤ f) (hj : f ≤ j)
    (ht : B.card+t ≤ crossSize X Y j)
    (hb : b ≤ c) (hc : ∀ u, hits X Y u ≤ c)
    (hq : (atLeast X Y (b+1)).card ≤ q) (hr : B.card+t+q ≤ p) :
    X.card*Y.card ≤ B.card*f+t*j+q*c+(p-B.card-t-q)*b := by
  let L := below (hits X Y) j
  have hsub : B ⊆ L := fun u hu => mem_below.mpr ((h _ hu).trans hj)
  have hlow : t ≤ (L \ B).card := by
    rw [card_sdiff_of_subset hsub]
    change B.card+t ≤ L.card at ht
    omega
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq hlow
  have hdu : Disjoint B U := disjoint_left.mpr fun a ha ha' => (mem_sdiff.mp (hU ha')).2 ha
  let W := (B ∪ U)ᶜ
  let R := W ∩ atLeast X Y (b+1)
  have hw : W.card+(B.card+t)=p := by
    have := card_compl_add_card (B ∪ U)
    rwa [card_union_of_disjoint hdu,hu,ZMod.card] at this
  have h₁ : ∑ u ∈ B, hits X Y u ≤ B.card*f := by
    simpa using sum_le_sum (s := B) h
  have h₂ : ∑ u ∈ U, hits X Y u ≤ t*j := by
    have hU' (u) (hh : u ∈ U) : hits X Y u ≤ j :=
      mem_below.mp (mem_sdiff.mp (hU hh)).1
    simpa [hu] using sum_le_sum (s := U) hU'
  have h₃ : ∑ u ∈ W, hits X Y u ≤ q*c+(p-B.card-t-q)*b := by
    have hle : R.card ≤ q := (card_le_card inter_subset_right).trans hq
    have hh (u) (hu' : u ∈ W) :
        hits X Y u ≤ b + if u ∈ R then c-b else 0 := by
      split
      · have := hc u;omega
      · rename_i hno
        have hn : ¬ b+1 ≤ hits X Y u :=
          fun ht => hno (mem_inter.mpr ⟨hu',mem_atLeast.mpr ht⟩)
        omega
    have hs := sum_le_sum (s := W) hh
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (show R ⊆ W from inter_subset_left),sum_const,smul_eq_mul] at hs
    have hw' : p-B.card-t-q+q=W.card := by omega
    nlinarith only [hs,Nat.mul_le_mul_right (c-b) hle,
      congrArg (fun a => a*b) hw',congrArg (fun a => q*a) (Nat.sub_add_cancel hb)]
  have hs := hits_sum X Y
  rw [← sum_add_sum_compl (B ∪ U),sum_union hdu] at hs
  exact hs.symm.le.trans (by simpa only [add_assoc] using Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)

theorem Profile.mass (h : Profile X B Y s b c q k) :
    X.card*Y.card ≤ B.card+(k+2)*(s+1)+q*c+(p-B.card-(k+2)-q)*b := by
  have h₀ : ∀ u ∈ B, hits X Y u ≤ 1 := h.avoid
  simpa only [mul_one] using split_sum h₀ (by omega : 1 ≤ s+1)
    (by have := h.low;omega : B.card+(k+2) ≤ crossSize X Y (s+1)) h.basic.2.1 h.cap
      h.next (by have := h.room;omega)

theorem Profile.two_peaks (h : Profile X B Y s b c q k) (hq : 1 ≤ q) :
    s+b+c ≤ X.card+Y.card := by
  obtain ⟨v,hv⟩ := h.peak
  have hex : ∃ u ∈ atLeast X Y b, u ≠ v := by
    by_contra! hn
    have hs : atLeast X Y b ⊆ {v} := fun u hu => mem_singleton.mpr (hn u hu)
    have := h.top.trans (card_le_card hs)
    rw [card_singleton] at this;omega
  obtain ⟨u,hu,hne⟩ := hex
  have ht := mem_atLeast.mp hu
  rw [hits_inter] at hv ht
  have hm := (h.bound (u-v) (sub_ne_zero.mpr hne)).1
  rw [loss_between] at hm
  have hx := card_sdiff_add_card_inter (shifted X u) (shifted X v)
  rw [shifted_card] at hx
  let U := shifted X u ∩ Y
  let V := shifted X v ∩ Y
  have h₁ : (U ∪ V).card ≤ Y.card := card_le_card (union_subset inter_subset_right inter_subset_right)
  have h₂ : (U ∩ V).card ≤ (shifted X u ∩ shifted X v).card :=
    card_le_card (inter_subset_inter inter_subset_left inter_subset_left)
  have h₃ := card_union_add_card_inter U V
  unfold U V at h₁ h₂ h₃
  omega

def price (x n y k s b c : ℕ) :=
  k*((b-(1+s))*(x-s+(c-b)))+x+4*c+(x-n)*c+(y-x)*(x-c)

theorem Profile.price_bound (h : Profile X B Y s b c q k) :
    price X.card B.card Y.card k s b c ≤ B.card*X.card := by
  let P := below (hits X Y) (s+1) \ B
  let R := atLeast X Y b
  have hp₁ : k ≤ P.card := by
    have hs : B ⊆ below (hits X Y) (s+1) := fun u hu =>
      mem_below.mpr ((show hits X Y u ≤ 1 from h.avoid u hu).trans (by omega))
    unfold P;rw [card_sdiff_of_subset hs]
    have hl := h.low;unfold crossSize at hl;omega
  have hp₂ : P ⊆ Bᶜ := fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hp₃ : ∀ u ∈ P, hits X Y u ≤ 1+s := fun _ hu =>
    (mem_below.mp (mem_sdiff.mp hu).1).trans (by omega)
  have hr₃ : ∀ u ∈ R, b ≤ hits X Y u := fun _ hu => mem_atLeast.mp hu
  have ⟨hb,hbc,hc⟩ := h.basic
  have hr₂ : R ⊆ Bᶜ := fun u hu => mem_compl.mpr fun hmem =>
    hb.not_ge ((hr₃ u hu).trans (h.avoid _ hmem))
  have ht := precise_bound h.prime (by have := h.many;have := h.room;omega)
    (card_pos.mp (by have := h.many;omega)) h.small h.order h.total h.avoid
    (hb.trans_le hbc) h.peak h.cap h.gain P R hp₁ hp₂ hp₃ h.top hr₂ hr₃
  rw [weight_gap_exact hbc hc] at ht
  exact ht

end Ouyang
