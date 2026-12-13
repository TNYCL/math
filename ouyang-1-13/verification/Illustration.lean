import Ouyang.Sharpness

/-! Sonuç raporunun ikinci sayfasındaki toplama tablosu. -/
namespace Ouyang.Illustration
open Finset

theorem table :
    let A : Finset (ZMod 13) := {0,1,2,3,4}
    let B : Finset (ZMod 13) := {0,1,2,3}
    let f : ZMod 13 → ZMod 13 := fun b => if b = 0 then 0 else 4
    A = segment 13 5 ∧ B = segment 13 4 ∧
      A.card = 5 ∧ B.card = 4 ∧ A.card + 2 * B.card = 13 ∧
      (∀ b ∈ B, f b ∈ A) ∧ restricted A B f = {1,2,3,4,5,6} ∧
      (restricted A B f).card + 3 = A.card + B.card := by
  decide +kernel

#print axioms Ouyang.Illustration.table
end Ouyang.Illustration
