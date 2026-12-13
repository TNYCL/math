module

public import Ouyang.NinetySix

/-! A putative obstruction with the fewest rows and saturation on both sides. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T X Y : Finset (ZMod p)}

def Minimum (A B T : Finset (ZMod p)) : Prop :=
  Obstruction A B T ∧ ∀ U V W : Finset (ZMod p), Obstruction U V W → B.card ≤ V.card

theorem minimum_of_obstruction (h : Obstruction A B T) :
    ∃ U V W : Finset (ZMod p), Minimum U V W := by
  classical
  have hex : ∃ n, ∃ U V W : Finset (ZMod p), Obstruction U V W ∧ V.card = n :=
    ⟨_,A,B,T,h,rfl⟩
  obtain ⟨U,V,W,ho,he⟩ := Nat.find_spec hex
  exact ⟨U,V,W,ho,fun X Y Z hx => he.trans_le (Nat.find_min' hex ⟨X,Y,Z,hx,rfl⟩)⟩

/-- The permissible increase in size when passing to a smaller compatible family of rows. -/
def Tight (X B Y : Finset (ZMod p)) : Prop :=
  Avoids X B Y ∧ ∀ U V : Finset (ZMod p), X ⊆ U → V.Nonempty → V.card < B.card →
    Avoids U V Y → U.card + V.card < X.card + B.card

theorem Minimum.tight (h : Minimum A B T) : Tight A B T := by
  have ⟨⟨ha,_,hx,hcap,he,hav⟩,hmin⟩ := h
  refine ⟨hav,?_⟩
  intro U V hsub hne hlt hnew
  by_contra! hbad
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq (s := U)
    (show A.card+B.card-V.card ≤ U.card by omega)
  have hv : Avoids W V T := fun b hb => (card_le_card (filter_subset_filter _ hW)).trans (hnew b hb)
  have := hmin W V T ⟨card_pos.mp (by omega),hne,by omega,by omega,by omega,hv⟩
  omega

theorem Minimum.dual (h : Minimum A B T) : Tight (-T) B (-A) := by
  have ⟨⟨ha,_,hx,hcap,he,hav⟩,hmin⟩ := h
  refine ⟨avoids_dual hav,?_⟩
  intro U V hsub hne hlt hnew
  by_contra! hbad
  rw [card_neg] at hbad
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq (s := U)
    (show T.card+B.card-V.card ≤ U.card by omega)
  have hv : Avoids W V (-A) := fun b hb => (card_le_card (filter_subset_filter _ hW)).trans (hnew b hb)
  have ht := avoids_dual hv
  rw [neg_neg] at ht
  have := hmin A V (-W) ⟨ha,hne,by omega,by omega,by rw [card_neg];omega,ht⟩
  omega

/-- Rows with at least one hit. -/
def active (X B Y : Finset (ZMod p)) := B.filter fun b => 1 ≤ hits X Y b

theorem Tight.twice (h : Tight X B Y) (hn : 2 ≤ B.card) (a : ZMod p) (ha : a ∉ X) :
    2 ≤ hits (active X B Y) Y a := by
  let U := (active X B Y).filter fun b => b+a ∈ Y
  by_contra! hbad
  have hu : U.card ≤ 1 := Nat.le_of_lt_succ hbad
  have hex : ∃ u ∈ B, ∀ b ∈ U, b=u := by
    by_cases h₀ : U.Nonempty
    · obtain ⟨u,hu'⟩ := h₀
      exact ⟨u,(mem_filter.mp (mem_filter.mp hu').1).1,
        fun b hb => card_le_one.mp hu _ hb _ hu'⟩
    obtain ⟨u,hu'⟩ := card_pos.mp (show 0 < B.card by omega)
    exact ⟨u,hu',fun b hb => (h₀ ⟨b,hb⟩).elim⟩
  obtain ⟨u,hu',honly⟩ := hex
  have hcard := card_erase_of_mem hu'
  have hnew : Avoids (insert a X) (B.erase u) Y := by
    intro b hb
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    rw [filter_insert]
    split
    · rename_i hhit
      have hm : (X.filter fun x => x+b ∈ Y).card = 0 := by
        by_contra! hpos
        exact hne (honly _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,by
          change 1 ≤ (X.filter fun x => x+b ∈ Y).card
          omega⟩,by rw [add_comm];exact hhit⟩))
      exact (card_insert_le _ _).trans (by omega)
    · exact h.1 b hb
  have hh := h.2 _ _ (subset_insert _ _) (card_pos.mp (by omega)) (by omega) hnew
  rw [card_insert_of_notMem ha] at hh
  omega

theorem Tight.extend (h : Tight X B Y) (u : ZMod p) (hu : 0 < loss B B u)
    (hu' : loss B B u < B.card) :
    loss (X \ (Y-B)) X u < loss B B u := by
  let V := B.filter fun b => b+u ∈ B
  let U := shifted (X \ (Y-B)) u ∪ X
  have hv : V.card+loss B B u=B.card := hits_loss B B u
  have hav : Avoids U V Y := by
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    apply le_trans _ (h.1 _ hb)
    apply card_le_card
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨?_,ha'⟩
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
      exact False.elim ((mem_sdiff.mp hc).2 (mem_sub.mpr ⟨_,ha',_,hb',by abel⟩))
    exact ha
  have hle := h.2 U V subset_union_right (card_pos.mp (by omega)) (by omega) hav
  unfold U at hle
  rw [← card_sdiff_add_card,← loss] at hle
  omega

end Ouyang
