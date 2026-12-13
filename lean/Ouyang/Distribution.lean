module

public import Ouyang.Correlation

/-! Compare intersection counts directly, without sorting or numerical approximation. -/
@[expose] public section

namespace Ouyang
open Finset
open scoped Pointwise

/-- If the counts above each level are ordered, so are their sums. -/
theorem sum_of_thresholds {α : Type*} (U V : Finset α) (f g : α → ℕ)
    (h : ∀ k, (U.filter fun u => k < f u).card ≤ (V.filter fun v => k < g v).card) :
    ∑ u ∈ U, f u ≤ ∑ v ∈ V, g v := by
  let M := (∑ u ∈ U, f u) + ∑ v ∈ V, g v
  have he (P : Finset α) (w : α → ℕ) (hw : (∑ i ∈ P, w i) ≤ M) :
      (∑ k ∈ range M, (P.filter fun i => k < w i).card) = ∑ i ∈ P, w i := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hi' := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi).trans hw
    rw [← card_filter, show (range M).filter (fun k => k < w i) = range (w i) by
      ext j; simp only [mem_filter, mem_range]; omega, card_range]
  rw [← he U f (Nat.le_add_right _ _), ← he V g (Nat.le_add_left _ _)]
  exact sum_le_sum fun k _ => h k

variable {p : ℕ} [NeZero p] {A B T : Finset (ZMod p)} {c r : ℕ}

/--
A weight measuring the second moment deficit of the intersection ratio under the upper bound c.
-/
def weight (r c x g : ℕ) := (c - g) * (x + r - g)

/--
Retain only the contribution of a shift that leaves a sufficiently large intersection in both
sets.
-/
def excess (A T : Finset (ZMod p)) (r c : ℕ) (u : ZMod p) :=
  (c - (loss T T u + r)) * hits A A u

omit [NeZero p] in
theorem weight_shift (h : ∀ b ∈ B, hits A T b ≤ r) (c : ℕ) {b : ZMod p} (hb : b ∈ B) (u : ZMod p) :
    excess A T r c u ≤ weight r c A.card (hits A T (b + u)) := by
  have hb' : hits A T b ≤ r := h b hb
  have ⟨h₁, h₂⟩ := hits_shift A T b u
  have he := hits_loss A A u
  exact Nat.mul_le_mul (by omega) (by omega)

/--
At each threshold Cauchy–Davenport bounds the number of shifts by the number of admissible rows
outside B. A row with maximal intersection lies outside the union.
-/
theorem excess_sum (hp : p.Prime) (hb : B.Nonempty) (h : ∀ b ∈ B, hits A T b ≤ r)
    (hc : r < c) (hmax : ∃ b, hits A T b = c) :
    (∑ u ∈ (univ : Finset (ZMod p)).erase 0, excess A T r c u) ≤
      ∑ v ∈ Bᶜ, weight r c A.card (hits A T v) := by
  obtain ⟨s, hs⟩ := hmax
  apply sum_of_thresholds
  intro k
  let U := (univ.erase (0 : ZMod p)).filter fun u => k < excess A T r c u
  let V := Bᶜ.filter fun v => k < weight r c A.card (hits A T v)
  have hu : (0 : ZMod p) ∉ U := fun h₀ => (mem_erase.mp (mem_filter.mp h₀).1).1 rfl
  have hdis : Disjoint B V := disjoint_left.mpr fun _ hb hv =>
    mem_compl.mp (mem_filter.mp hv).1 hb
  have hinc : B + insert 0 U ⊆ B ∪ V := by
    intro z hz
    obtain ⟨b, hbm, u, hu', rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp hu' with rfl | hu'
    · exact mem_union_left _ (by simpa)
    by_cases hv : b + u ∈ B
    · exact mem_union_left _ hv
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hv,
      lt_of_lt_of_le (mem_filter.mp hu').2 (weight_shift h c hbm u)⟩)
  have hs' : s ∉ B ∪ V := by
    intro hmem
    rcases mem_union.mp hmem with hsB | hsV
    · have hle : hits A T s ≤ r := h s hsB
      omega
    · have hlt := (mem_filter.mp hsV).2
      simp [hs, weight] at hlt
  have hlt := card_lt_card (show B ∪ V ⊂ univ from
    ⟨subset_univ _, fun h => hs' (h (mem_univ s))⟩)
  have hle := (ZMod.cauchy_davenport hp hb (insert_nonempty 0 U)).trans (card_le_card hinc)
  rw [card_insert_of_notMem hu, card_union_of_disjoint hdis] at hle
  rw [card_union_of_disjoint hdis, card_univ, ZMod.card] at hlt
  change U.card ≤ V.card
  omega

end Ouyang
