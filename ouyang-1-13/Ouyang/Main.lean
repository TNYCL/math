module

public import Ouyang.Conclusion
public import Ouyang.Scans.P251

/-!
Ouyang, Varsayım 1.13. Boş olmayan iki kümenin elemanları toplanırken
her satırda en çok bir sütun silinmesine izin veriliyor.
-/
public section
namespace Ouyang
open Finset Scans

theorem finite_part : ∀ p ∈ candidatePrimes, Eliminated p := by
  simp only [candidatePrimes,List.forall_mem_cons]
  exact ⟨eliminated29,eliminated31,eliminated37,eliminated41,eliminated43,eliminated47,
    eliminated53,eliminated59,eliminated61,eliminated67,eliminated71,eliminated73,
    eliminated79,eliminated83,eliminated89,eliminated97,eliminated101,eliminated103,
    eliminated107,eliminated109,eliminated113,eliminated127,eliminated131,eliminated137,
    eliminated139,eliminated149,eliminated151,eliminated157,eliminated163,eliminated167,
    eliminated173,eliminated179,eliminated181,eliminated191,eliminated193,eliminated197,
    eliminated199,eliminated211,eliminated223,eliminated227,eliminated229,eliminated233,
    eliminated239,eliminated241,eliminated251,List.forall_mem_nil _⟩

theorem no_obstruction (p : ℕ) : Eliminated p := finish_obstructions finite_part p

/-- Satırın seçtiği sütun A dışında da olabilir. Bu durumda o satırda silme yoktur. -/
theorem ouyang_bound {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (f : ZMod p → ZMod p) (hb : B.Nonempty) (hx : B.card ≤ A.card)
    (hcap : A.card+2*B.card ≤ p) : LowerBound A B f :=
  lower_of_eliminated (no_obstruction p) hp A B f hb hx hcap

/-- Boş olmayan kümeler için makaledeki eşitsizlik. -/
theorem ouyang_1_13 : Conjecture := by
  intro p hp A B f _ hb hx hcap _
  exact ouyang_bound hp A B f hb hx hcap

/-- Fonksiyonun tanım kümesi B, değer kümesi A olarak yazılan biçim. -/
theorem ouyang_function {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (f : ↥B → ↥A) (hb : B.Nonempty) (hx : B.card ≤ A.card)
    (hcap : A.card+2*B.card ≤ p) :
    A.card+B.card ≤ (functionSumset A B f).card+3 := by
  rw [function_sumset_eq]
  exact ouyang_bound hp A B _ hb hx hcap

/-- Boş kümeler de kabul edilirse bütün istisnaları belirleyen koşul. -/
theorem bound_iff {p : ℕ} (hp : p.Prime) (A B : Finset (ZMod p))
    (f : ZMod p → ZMod p) (hx : B.card ≤ A.card) (hcap : A.card+2*B.card ≤ p) :
    LowerBound A B f ↔ B.Nonempty ∨ A.card ≤ 3 := by
  by_cases hb : B.Nonempty
  · exact iff_of_true (ouyang_bound hp A B f hb hx hcap) (Or.inl hb)
  have he : B=∅ := not_nonempty_iff_eq_empty.mp hb
  subst B
  simp [LowerBound,restricted]

end Ouyang
