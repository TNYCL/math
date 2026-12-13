module

public import Ouyang.Definitions
public import Mathlib.Tactic.NormNum

/-! The empty-set convention and tests for false positives. -/
@[expose] public section
namespace Ouyang
open Finset

/--
In a literal reading of 1.13, empty B violates the inequality. The research question for
nonempty sets is unaffected.
-/
theorem literal_fails : ¬ LiteralStatement := by
  intro h
  have bound := h 5 (by decide) ({0,1,2,3} : Finset (ZMod 5)) ∅ (fun _ => 0)
    (by decide) (by decide) (by simp [ValidMap])
  exact (by unfold LowerBound; decide : ¬ LowerBound ({0,1,2,3} : Finset (ZMod 5)) ∅ (fun _ => 0)) bound

/-- Deleted columns in the four-row example modulo 13. -/
def exampleMap (b : ZMod 13) : ZMod 13 :=
  if b = 0 then 10 else if b = 3 then 1 else 12

def exampleA : Finset (ZMod 13) := {10,11,12,0,1}
def exampleB : Finset (ZMod 13) := {0,1,2,3}

/-- Two rows in the example use the same column, which is allowed. -/
theorem example_valid :
    exampleA.Nonempty ∧ exampleB.Nonempty ∧ exampleB.card ≤ exampleA.card ∧
    exampleA.card + 2 * exampleB.card = 13 ∧
    (∀ b ∈ exampleB, exampleMap b ∈ exampleA) ∧
    restricted exampleA exampleB exampleMap = {0,1,2,3,11,12} ∧
    exampleA.card + exampleB.card = (restricted exampleA exampleB exampleMap).card + 3 := by
  decide +kernel

/--
Ouyang 1.11(i) with p = 13, k = 2, ℓ = 1. The sets in this example exceed the size limit by
six.
-/
def outsideA : Finset (ZMod 13) := {0,2,4,5,6,7,8,9,10,11,12}
def outsideB : Finset (ZMod 13) := {0,12,11,10}
def outsideMap (b : ZMod 13) : ZMod 13 :=
  if b = 0 then 0 else if b = 10 then 4 else 2

/-- The inequality fails outside the required size range. -/
theorem outside_control :
    outsideB.card ≤ outsideA.card ∧ outsideA.card + 2 * outsideB.card = 13 + 6 ∧
    (∀ b ∈ outsideB, outsideMap b ∈ outsideA) ∧
    (restricted outsideA outsideB outsideMap).card = 11 ∧
    (restricted outsideA outsideB outsideMap).card + 3 < outsideA.card + outsideB.card := by
  decide +kernel

end Ouyang
