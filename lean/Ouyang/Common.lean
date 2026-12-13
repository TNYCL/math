module

public import Ouyang.LongAtom
public import Ouyang.Multiplicity
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! A common subset with at least two placements inside each of the two large sets. -/
@[expose] public section
namespace Ouyang
open Finset
open scoped Pointwise

variable {p : ℕ} [NeZero p] {X Y B Z : Finset (ZMod p)}

/-- Two different translates of a set lie in S. -/
def Twice (C S : Finset (ZMod p)) : Prop :=
  ∃ u v, u ≠ v ∧ (∀ a ∈ C, a+u ∈ S) ∧ (∀ a ∈ C, a+v ∈ S)

/-- Shifts taking at least i points from C into X. -/
def atLeast (C X : Finset (ZMod p)) (i : ℕ) :=
  univ.filter fun u => i ≤ hits C X u

@[simp] theorem mem_atLeast {C X : Finset (ZMod p)} {u : ZMod p} {i : ℕ} :
    u ∈ atLeast C X i ↔ i ≤ hits C X u := by simp [atLeast]

theorem Twice.many {C : Finset (ZMod p)} (h : Twice C X) {i : ℕ} (hi : i ≤ C.card) :
    2 ≤ (atLeast C X i).card := by
  obtain ⟨u,v,hne,hu,hv⟩ := h
  have hm (b) (hb : ∀ a ∈ C, a+b ∈ X) : b ∈ atLeast C X i := by
    rw [mem_atLeast, hits, filter_true_of_mem hb]
    exact hi
  exact one_lt_card.mpr ⟨_,hm u hu,_,hm v hv,hne⟩

theorem atLeast_one (C X : Finset (ZMod p)) : atLeast C X 1 = X-C := by
  ext u
  rw [mem_atLeast,hits, show (1 : ℕ) = Nat.succ 0 from rfl, Nat.succ_le_iff, card_pos]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    exact mem_sub.mpr ⟨a+u,hx,a,ha,add_sub_cancel_left _ _⟩
  · intro h
    obtain ⟨x,hx,a,ha,rfl⟩ := mem_sub.mp h
    exact ⟨a,mem_filter.mpr ⟨ha,by rw [show a + (x-a) = x by abel]; exact hx⟩⟩

theorem positive_hits (C X : Finset (ZMod p)) :
    ∑ u ∈ X-C, hits C X u = C.card * X.card := by
  rw [← hits_sum]
  apply sum_subset (subset_univ _)
  intro u _ hu
  rw [← atLeast_one] at hu
  have : ¬ 1 ≤ hits C X u := fun h => hu (mem_atLeast.mpr h)
  omega

theorem small_difference (hp : p.Prime) (hn : 4 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y) :
    (X-X).card ≤ 9 * X.card := by
  have hlin := linear_side hp hn hx hy he h
  obtain ⟨f,_,hf⟩ := map_of_avoids (show X.Nonempty from card_pos.mp (by omega)) h
  have hsub : X+B ⊆ Yᶜ ∪ B.image (fun b => f b+b) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    by_cases he : a = f b
    · exact mem_union_right _ (mem_image.mpr ⟨b,hb,by rw [he]⟩)
    · exact mem_union_left _ (mem_compl.mpr fun hm =>
        disjoint_left.mp hf (mem_restricted.mpr ⟨b,hb,a,ha,he,rfl⟩) hm)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_compl,ZMod.card] at hcard
  have hi : (B.image fun b => f b+b).card ≤ B.card := card_image_le
  have hsum : (X+B).card ≤ X.card + 2*B.card := by omega
  have hr := ruzsa_triangle_inequality_sub_add_add X B X
  have hr' := hr.trans (Nat.mul_le_mul hsum hsum)
  have hs : (X-X).card * B.card ≤ 9 * X.card * B.card := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show X.card ≤ 4 * B.card by omega)
    nlinarith [congrArg (fun z => z * X.card) ha, congrArg (fun z => z * B.card) ha,
      congrArg (fun z => z * a) hb]
  exact Nat.le_of_mul_le_mul_right hs (by omega)

/-- Some nonzero difference in Z has sufficiently high multiplicity. -/
theorem repeated_difference (hsize : 4 ≤ X.card) (hsmall : (X-X).card ≤ 9*X.card)
    (hz : Z ⊆ X) (hbound : X.card + 2 ≤ 2*Z.card) :
    ∃ d : ZMod p, d ≠ 0 ∧ X.card ≤ 36 * hits Z Z d := by
  have h₀ : (0 : ZMod p) ∈ Z-Z := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by omega)
    exact mem_sub.mpr ⟨z,hz,z,hz,sub_self _⟩
  have hsum := positive_hits Z Z
  rw [← add_sum_erase _ _ h₀,hits_zero] at hsum
  let U := (Z-Z).erase 0
  have hcard : U.card ≤ 9*X.card :=
    card_erase_le.trans ((card_le_card (Finset.sub_subset_sub hz hz)).trans hsmall)
  by_contra! h
  have hl : (∑ d ∈ U, 36*hits Z Z d) ≤ U.card * X.card := by
    have heq : U.card * X.card = ∑ _ ∈ U, X.card := (sum_const_nat fun _ _ => rfl).symm
    rw [heq]
    exact sum_le_sum fun d hd => (h d (mem_erase.mp hd).1).le
  rw [← mul_sum] at hl
  have hle := hl.trans (Nat.mul_le_mul_right X.card hcard)
  have hsq := Nat.mul_le_mul hbound hbound
  unfold U at hle
  nlinarith

theorem common_twice (hp : p.Prime) (hn : 4 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y) :
    ∃ C, C ⊆ X ∧ X.card ≤ 36*C.card ∧ Twice C X ∧ Twice C Y := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (hits X Y) univ_nonempty
  let Z := X.filter fun x => x+s ∈ Y
  have hh : X.card + 2 ≤ 2 * Z.card := by
    have hmax := max_hits_bound (r := 1) h (fun z => hs z (mem_univ _))
    rw [mul_one] at hmax
    change X.card * Y.card + B.card * Z.card ≤ B.card+p*Z.card at hmax
    exact maximum_bound hn hx hy he hmax
  obtain ⟨d,hd,hd'⟩ := repeated_difference (by omega : 4 ≤ X.card)
    (small_difference hp hn hx hy he h) (show Z ⊆ X from filter_subset _ _) hh
  let C := Z.filter fun x => x+d ∈ Z
  have hC (a) (ha : a ∈ C) :
      a ∈ X ∧ a+s ∈ Y ∧ a+d ∈ X ∧ a+(d+s) ∈ Y := by
    obtain ⟨hz,hz'⟩ := mem_filter.mp ha
    obtain ⟨hx,hy⟩ := mem_filter.mp hz
    obtain ⟨hx',hy'⟩ := mem_filter.mp hz'
    exact ⟨hx,hy,hx',by rwa [← add_assoc]⟩
  exact ⟨C,fun a ha => (hC a ha).1,hd',
    ⟨0,d,hd.symm,fun a ha => by simpa using (hC a ha).1,fun a ha => (hC a ha).2.2.1⟩,
    ⟨s,d+s,fun h => hd (by simpa using h.symm),fun a ha => (hC a ha).2.1,
      fun a ha => (hC a ha).2.2.2⟩⟩

end Ouyang
