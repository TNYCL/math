module

public import Ouyang.Main
public import Ouyang.Sharpness
public import Mathlib.Data.Set.Card

/-!
Asıl ifadeyi yalnızca Mathlib gösterimiyle de veriyoruz. Ardından satır sayısı
sıfır veya bir olduğunda ne olduğunu ekleyip tüm boyutlarda minimumu belirliyoruz.
-/
@[expose] public section
namespace Ouyang
open Finset
variable {p m n : ℕ}

theorem sumset_formula (A B : Finset (ZMod p)) (f : ↥B → ↥A) :
    {z : ZMod p | ∃ (a : ↥A) (b : ↥B), a ≠ f b ∧ a.val + b.val = z} =
      (functionSumset A B f : Set (ZMod p)) := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_coe, functionSumset, mem_biUnion, mem_attach,
    true_and, mem_row]
  constructor
  · rintro ⟨a,b,hne,he⟩
    exact ⟨b,a.val,a.property,fun h => hne (Subtype.ext h),he⟩
  · rintro ⟨b,a,ha,hne,he⟩
    exact ⟨⟨a,ha⟩,b,fun h => hne (congrArg Subtype.val h),he⟩

/-- Makalenin tam sayı eşitsizliği, boş satır kümesi de hesaba katılarak. -/
theorem ouyang_explicit_iff (hp : p.Prime) (A B : Finset (ZMod p)) (f : ↥B → ↥A)
    (hx : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p) :
    ((A.card : ℤ) + B.card - 3 ≤
      ({z : ZMod p | ∃ (a : ↥A) (b : ↥B), a ≠ f b ∧ a.val + b.val = z}.ncard : ℤ)) ↔
      B.Nonempty ∨ A.card ≤ 3 := by
  rw [sumset_formula, Set.ncard_coe_finset, function_sumset_eq,
    ← bound_iff hp A B (fun b => if h : b ∈ B then (f ⟨b,h⟩).val else 0) hx hcap]
  unfold LowerBound
  omega

/-- Bu teoremin ifadesinde projeye özgü tanım yoktur. -/
theorem ouyang_explicit (hp : p.Prime) (A B : Finset (ZMod p)) (f : ↥B → ↥A)
    (hb : B.Nonempty) (hx : B.card ≤ A.card) (hcap : A.card + 2 * B.card ≤ p) :
    (A.card : ℤ) + B.card - 3 ≤
      ({z : ZMod p | ∃ (a : ↥A) (b : ↥B), a ≠ f b ∧ a.val + b.val = z}.ncard : ℤ) :=
  (ouyang_explicit_iff hp A B f hx hcap).mpr (Or.inl hb)

theorem no_rows (A B : Finset (ZMod p)) (f : ↥B → ↥A) (hn : B.card = 0) :
    (functionSumset A B f).card = 0 := by
  rw [function_sumset_eq]
  simp [restricted, card_eq_zero.mp hn]

theorem one_row (A B : Finset (ZMod p)) (f : ↥B → ↥A) (hn : B.card = 1) :
    (functionSumset A B f).card = A.card - 1 := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (show B.attach.card = 1 by rw [card_attach, hn])
  unfold functionSumset
  rw [hb, singleton_biUnion, row_size (f b).property]

theorem restrict_valid (A B : Finset (ZMod p)) (g : ZMod p → ZMod p)
    (hg : ValidMap A B g) :
    functionSumset A B (fun b => ⟨g b.val,hg b.val b.property⟩) = restricted A B g := by
  ext z
  simp only [functionSumset, mem_biUnion, mem_attach, true_and, mem_row, mem_restricted]
  constructor
  · rintro ⟨b,a,ha,hne,he⟩
    exact ⟨b.val,b.property,a,ha,hne,he⟩
  · rintro ⟨b,hb,a,ha,hne,he⟩
    exact ⟨⟨b,hb⟩,a,ha,hne,he⟩

/-- Uygun her boyut çifti için alt sınırın hem geçerli hem de ulaşılabilir olduğunu söyler. -/
theorem exact_minimum (hp : p.Prime) (hm : n ≤ m) (hcap : m + 2 * n ≤ p) :
    IsLeast {r : ℕ | ∃ (A B : Finset (ZMod p)) (f : ↥B → ↥A),
      A.card = m ∧ B.card = n ∧
      {z : ZMod p | ∃ (a : ↥A) (b : ↥B), a ≠ f b ∧ a.val + b.val = z}.ncard = r}
      (if n = 0 then 0 else if n = 1 then m - 1 else m + n - 3) := by
  constructor
  · by_cases hn : 2 ≤ n
    · obtain ⟨A,B,g,ha,hb,hg,he⟩ := sharp_for_sizes hn hm hcap
      refine ⟨A,B,fun b => ⟨g b.val,hg b.val b.property⟩,ha,hb,?_⟩
      rw [sumset_formula, Set.ncard_coe_finset, restrict_valid]
      simp only [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1)]
      omega
    have ha := segment_card (show m ≤ p by omega)
    have hb := segment_card (show n ≤ p by omega)
    have hv : ValidMap (segment p m) (segment p n) (cutEnds m) := by
      intro b h
      have := card_pos.mpr (show (segment p n).Nonempty from ⟨b,h⟩)
      exact cut_ends_valid p n (by omega) b h
    refine ⟨segment p m,segment p n,fun b => ⟨cutEnds m b.val,hv b.val b.property⟩,ha,hb,?_⟩
    rw [sumset_formula, Set.ncard_coe_finset]
    split
    · next h => exact no_rows _ _ _ (hb.trans h)
    have h : n = 1 := by omega
    rw [ite_eq_left h, one_row _ _ _ (hb.trans h), ha]
  · rintro r ⟨A,B,f,rfl,rfl,rfl⟩
    rw [sumset_formula, Set.ncard_coe_finset]
    split
    · exact Nat.zero_le _
    split
    · next h => exact le_of_eq (one_row _ _ _ h).symm
    have he := ouyang_function hp A B f (card_pos.mp (by omega)) hm hcap
    omega

end Ouyang
