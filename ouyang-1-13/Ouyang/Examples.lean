module

public import Ouyang.Definitions
public import Mathlib.Tactic.NormNum

/-! Yazımdaki boş küme ayrıntısı ve yanlış pozitifleri yakalayan denetim örnekleri. -/
@[expose] public section
namespace Ouyang
open Finset

/-- 1.13 kelimesi kelimesine okunursa boş B ile eşitsizlik bozulur.
Bu gözlem boş olmayan kümelerle ilgili araştırma sorusuna bir karşı örnek değildir. -/
theorem literal_fails : ¬ LiteralStatement := by
  intro h
  have bound := h 5 (by decide) ({0,1,2,3} : Finset (ZMod 5)) ∅ (fun _ => 0)
    (by decide) (by decide) (by simp [ValidMap])
  exact (by unfold LowerBound; decide : ¬ LowerBound ({0,1,2,3} : Finset (ZMod 5)) ∅ (fun _ => 0)) bound

/-- 13'e göre dört satırlı tablonun silinen sütunları. -/
def exampleMap (b : ZMod 13) : ZMod 13 :=
  if b = 0 then 10 else if b = 3 then 1 else 12

def exampleA : Finset (ZMod 13) := {10,11,12,0,1}
def exampleB : Finset (ZMod 13) := {0,1,2,3}

/-- Örneğin iki satırı aynı sütunu kullanır, bu seçim geçerlidir. -/
theorem example_valid :
    exampleA.Nonempty ∧ exampleB.Nonempty ∧ exampleB.card ≤ exampleA.card ∧
    exampleA.card + 2 * exampleB.card = 13 ∧
    (∀ b ∈ exampleB, exampleMap b ∈ exampleA) ∧
    restricted exampleA exampleB exampleMap = {0,1,2,3,11,12} ∧
    exampleA.card + exampleB.card = (restricted exampleA exampleB exampleMap).card + 3 := by
  decide +kernel

/-- Ouyang 1.11(i) için p = 13, k = 2, ℓ = 1.
Küme boyutu koşulunu altı aşan bu örneğin kümeleri. -/
def outsideA : Finset (ZMod 13) := {0,2,4,5,6,7,8,9,10,11,12}
def outsideB : Finset (ZMod 13) := {0,12,11,10}
def outsideMap (b : ZMod 13) : ZMod 13 :=
  if b = 0 then 0 else if b = 10 then 4 else 2

/-- Eşitsizlik bozulur ama gerekli boyut koşulu sağlanmaz. -/
theorem outside_control :
    outsideB.card ≤ outsideA.card ∧ outsideA.card + 2 * outsideB.card = 13 + 6 ∧
    (∀ b ∈ outsideB, outsideMap b ∈ outsideA) ∧
    (restricted outsideA outsideB outsideMap).card = 11 ∧
    (restricted outsideA outsideB outsideMap).card + 3 < outsideA.card + outsideB.card := by
  decide +kernel

end Ouyang
