module

public import Ouyang.Slices

/-!
Completeness of the list of small primes and passage from obstructions back to the original
inequality.
-/
@[expose] public section
namespace Ouyang
open Finset

def candidatePrimes : List ℕ :=
  [29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,
   131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,
   233,239,241,251]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem candidate_complete {p : ℕ} (hp : p.Prime) (hl : 27 ≤ p) (hu : p ≤ 251) :
    p ∈ candidatePrimes := by
  have hall : throughout 27 251 (fun i => !(decide i.Prime) || candidatePrimes.contains i) := by
    decide +kernel
  have := throughout_apply hall hl hu
  simpa only [hp,decide_true,Bool.not_true,Bool.false_or,List.contains_iff_mem] using this

theorem finish_obstructions (h : ∀ p ∈ candidatePrimes, Eliminated p) (p : ℕ) :
    Eliminated p := by
  intro hp A B T ho
  have hn := (ninety_six_obstruction hp ho).1
  have hcap := ho.2.2.2.1
  have hx := ho.2.2.1
  have hu := byte_prime hp ho
  exact h p (candidate_complete hp (by omega) hu) hp A B T ho

/-- The row and column sets are the domain and codomain of the function. -/
def functionSumset {p : ℕ} (A B : Finset (ZMod p)) (f : ↥B → ↥A) : Finset (ZMod p) :=
  B.attach.biUnion (fun b => row A b.val (f b).val)

theorem function_sumset_eq {p : ℕ} (A B : Finset (ZMod p)) (f : ↥B → ↥A) :
    functionSumset A B f =
      restricted A B (fun b => if h : b ∈ B then (f ⟨b,h⟩).val else 0) := by
  ext z
  simp only [functionSumset,mem_biUnion,mem_attach,true_and,mem_row,mem_restricted]
  constructor
  · rintro ⟨⟨b,hb⟩,a,ha,hne,he⟩
    exact ⟨b,hb,a,ha,by simpa only [dite_eq_left hb] using hne,he⟩
  rintro ⟨b,hb,a,ha,hne,he⟩
  exact ⟨⟨b,hb⟩,a,ha,by simpa only [dite_eq_left hb] using hne,he⟩

theorem lower_of_eliminated {p : ℕ} (he : Eliminated p)
    (hp : p.Prime) (A B : Finset (ZMod p)) (f : ZMod p → ZMod p)
    (hb : B.Nonempty) (hx : B.card ≤ A.card) (hcap : A.card+2*B.card ≤ p) :
    LowerBound A B f := by
  by_contra hbad
  obtain ⟨T,ho⟩ := obstruction_of_failure hp (card_pos.mp (hb.card_pos.trans_le hx)) hb hx hcap hbad
  exact he hp A B T ho

end Ouyang
