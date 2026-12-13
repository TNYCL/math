module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Independent statements for the comparator. This file contains only the questions.
The four placeholders are intentional and confined to this separate library.
No proof in Ouyang imports this file. The solution must supply all four proofs.
-/

public section
namespace Ouyang
variable {p m n : ℕ}

theorem ouyang_explicit (hp : Nat.Prime p) (A B : Finset (ZMod p)) (f : B → A)
    (hne : B.Nonempty) (hsize : B.card ≤ A.card) (h : A.card + 2 * B.card ≤ p) :
    (A.card : ℤ) + B.card - 3 ≤
    ({s : ZMod p | ∃ (a : A) (b : B), a ≠ f b ∧ a.val + b.val = s}.ncard : ℤ) := by
  sorry

theorem ouyang_explicit_iff (hp : Nat.Prime p) (A B : Finset (ZMod p)) (f : B → A)
    (hsize : B.card ≤ A.card) (h : A.card + 2 * B.card ≤ p) :
    ((A.card : ℤ) + B.card - 3 ≤
      ({s : ZMod p | ∃ (a : A) (b : B), a ≠ f b ∧ a.val + b.val = s}.ncard : ℤ)) ↔
      B.Nonempty ∨ A.card ≤ 3 := by
  sorry

theorem exact_minimum (hp : Nat.Prime p) (hsize : n ≤ m) (h : m + 2 * n ≤ p) :
    IsLeast {r : ℕ | ∃ (A B : Finset (ZMod p)) (f : B → A),
      A.card = m ∧ B.card = n ∧
      {s : ZMod p | ∃ (a : A) (b : B), a ≠ f b ∧ a.val + b.val = s}.ncard = r}
      (if n = 0 then 0 else if n = 1 then m - 1 else m + n - 3) := by
  sorry

theorem coefficient_iff (c : ℝ) :
    (∀ q : ℕ, Nat.Prime q → ∀ (A B : Finset (ZMod q)) (f : B → A),
      B.Nonempty → B.card ≤ A.card → (A.card : ℝ) + c * B.card ≤ (q : ℝ) →
      (A.card : ℤ) + B.card - 3 ≤
      ({s : ZMod q | ∃ (a : A) (b : B), a ≠ f b ∧ a.val + b.val = s}.ncard : ℤ)) ↔
      2 ≤ c := by
  sorry

end Ouyang
