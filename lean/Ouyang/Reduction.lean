module

public import Ouyang.Definitions

/-! Both implications of the missing-sums reduction. -/

@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} {A B T : Finset (ZMod p)} {f : ZMod p → ZMod p}

/-- If a valid deletion removes all values of T, each row meets T in at most one cell. -/
theorem avoids_of_disjoint (h : Disjoint (restricted A B f) T) : Avoids A B T := by
  intro b hb
  have unique : ∀ a ∈ A, a + b ∈ T → a = f b := by
    intro a ha hat
    by_contra hne
    exact disjoint_left.mp h (mem_restricted.mpr ⟨b, hb, a, ha, hne, rfl⟩) hat
  rw [card_le_one]
  intro a ha c hc
  obtain ⟨ha, hat⟩ := mem_filter.mp ha
  obtain ⟨hc, hct⟩ := mem_filter.mp hc
  exact (unique a ha hat).trans (unique c hc hct).symm

/-- Choose the unique intersecting cell when it exists and any cell otherwise. -/
theorem map_of_avoids (hA : A.Nonempty) (h : Avoids A B T) :
    ∃ f, ValidMap A B f ∧ Disjoint (restricted A B f) T := by
  classical
  obtain ⟨start, hstart⟩ := hA
  have select : ∀ b : ZMod p, ∃ c ∈ A, b ∈ B → ∀ a ∈ A, a + b ∈ T → a = c := by
    intro b
    by_cases he : ∃ c ∈ A, c + b ∈ T
    · obtain ⟨c, hc, hct⟩ := he
      refine ⟨c, hc, ?_⟩
      intro hb a ha hat
      exact card_le_one.mp (h b hb) a (mem_filter.mpr ⟨ha, hat⟩)
        c (mem_filter.mpr ⟨hc, hct⟩)
    · exact ⟨start, hstart, fun _ a ha hat => (he ⟨a, ha, hat⟩).elim⟩
  choose f hf hgood using select
  refine ⟨f, fun b _ => hf b, disjoint_left.mpr ?_⟩
  intro x hx hxt
  obtain ⟨b, hb, a, ha, hne, rfl⟩ := mem_restricted.mp hx
  exact hne (hgood b hb a ha hxt)

/-- Every genuine violation yields a set T of the size used in the search. -/
theorem obstruction_of_failure (hp : p.Prime) (hA : A.Nonempty) (hB : B.Nonempty)
    (hsize : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p)
    (hfail : ¬ LowerBound A B f) : ∃ T, Obstruction A B T := by
  let : NeZero p := ⟨hp.ne_zero⟩
  unfold LowerBound at hfail
  have hcard : p + 4 - (A.card + B.card) ≤ (restricted A B f)ᶜ.card := by
    rw [card_compl, ZMod.card]
    omega
  obtain ⟨T, hsub, hT⟩ := exists_subset_card_eq hcard
  refine ⟨T, hA, hB, hsize, hcap, by omega, avoids_of_disjoint (f := f) ?_⟩
  exact disjoint_left.mpr (fun _ hx ht => mem_compl.mp (hsub ht) hx)

/-- An obstruction found by the search violates the original inequality. -/
theorem failure_of_obstruction (hp : p.Prime) (h : Obstruction A B T) :
    ∃ f, ValidMap A B f ∧ ¬ LowerBound A B f := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ha, _, _, _, hsize, havoid⟩ := h
  obtain ⟨f, hf, hd⟩ := map_of_avoids ha havoid
  refine ⟨f, hf, ?_⟩
  have hc := card_le_univ (restricted A B f ∪ T)
  rw [ZMod.card, card_union_of_disjoint hd] at hc
  unfold LowerBound
  omega

/-- Equivalence of the search problem and the original question for nonempty sets. -/
theorem counterexample_iff_obstruction :
    ¬ Conjecture ↔ ∃ (p : ℕ) (A B T : Finset (ZMod p)), p.Prime ∧ Obstruction A B T := by
  constructor
  · intro h
    by_contra hnone
    apply h
    intro p hp A B f hA hB hsize hcap _hmap
    by_contra hfail
    obtain ⟨T, ht⟩ := obstruction_of_failure hp hA hB hsize hcap hfail
    exact hnone ⟨p, A, B, T, hp, ht⟩
  · rintro ⟨p, A, B, T, hp, ht⟩ hc
    obtain ⟨f, hf, hfail⟩ := failure_of_obstruction hp ht
    obtain ⟨hA, hB, hsize, hcap, _, _⟩ := ht
    exact hfail (hc p hp A B f hA hB hsize hcap hf)

end Ouyang
