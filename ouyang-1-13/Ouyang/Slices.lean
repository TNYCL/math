module

public import Ouyang.Coverage

/-!
Aynı asalın ardışık satır aralıklarını bağımsız olarak denetleyip birleştirme.
-/
public section
namespace Ouyang

theorem adjacent {i j k : ℕ} {f : ℕ → Bool}
    (h : throughout i j f) (h' : throughout (j+1) k f) : throughout i k f := by
  rw [throughout,List.all_eq_true]
  intro n hn
  obtain ⟨a,ha,he⟩ := List.mem_range'.mp hn
  by_cases hj : n ≤ j
  · exact throughout_apply h (by omega) hj
  exact throughout_apply h' (by omega) (by omega)

end Ouyang
