module

public import Ouyang.Definitions

/-!
Equality examples for two or more rows. The calculation is independent of the main proof.
-/
@[expose] public section
namespace Ouyang
open Finset

def segment (p m : ℕ) : Finset (ZMod p) := (range m).image fun a : ℕ => (a : ZMod p)

def cutEnds (m : ℕ) {p : ℕ} (b : ZMod p) : ZMod p :=
  if b=0 then 0 else ((m-1 : ℕ) : ZMod p)

variable {p m n : ℕ}

theorem segment_card (hm : m ≤ p) : (segment p m).card=m := by
  unfold segment
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  have he' := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hm),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hm)] at he'

theorem cast_ne {i j : ℕ} (hi : i < p) (hj : j < p) (h : i ≠ j) :
    (i : ZMod p) ≠ (j : ZMod p) := by
  intro he
  have he' := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at he'
  exact h he'

theorem cut_ends_valid (p n : ℕ) (hm : 1 ≤ m) :
    ValidMap (segment p m) (segment p n) (cutEnds m) := by
  intro b _
  unfold segment cutEnds
  split
  · exact mem_image.mpr ⟨0,mem_range.mpr hm,Nat.cast_zero⟩
  exact mem_image.mpr ⟨m-1,mem_range.mpr (by omega),rfl⟩

theorem segment_totals (hn : 2 ≤ n) (hm : n ≤ m) (hcap : m+2*n ≤ p) :
    restricted (segment p m) (segment p n) (cutEnds m) =
      (range (m+n-3)).image (fun i => ((i+1 : ℕ) : ZMod p)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨b,hb,a,ha,hne,rfl⟩ := mem_restricted.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [mem_range] at hi hj
    have hr : 1 ≤ i+j ∧ i+j ≤ m+n-3 := by
      by_cases hj' : j=0
      · subst j
        have : i ≠ 0 := fun he => hne (by simp [he,cutEnds])
        omega
      have hzero : (j : ZMod p) ≠ 0 := by
        simpa using cast_ne (p := p) (by omega : j < p) (by omega : 0 < p) hj'
      rw [cutEnds,ite_eq_right hzero] at hne
      have : i ≠ m-1 := fun he => hne (by rw [he])
      omega
    refine mem_image.mpr ⟨i+j-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hr.1,Nat.cast_add]
  intro hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  rw [mem_range] at hi
  by_cases hi' : i+1 < m
  · refine mem_restricted.mpr ⟨0,mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.cast_zero⟩,
      ↑(i+1),mem_image.mpr ⟨i+1,mem_range.mpr hi',rfl⟩,?_,add_zero _⟩
    simpa [cutEnds] using cast_ne (p := p) (by omega : i+1 < p) (by omega : 0 < p)
      (by omega : i+1 ≠ 0)
  let j := i+1-(m-2)
  have hj : 1 ≤ j ∧ j < n ∧ m-2+j=i+1 := by unfold j;omega
  have hzero : (j : ZMod p) ≠ 0 := by
    simpa using cast_ne (p := p) (by omega : j < p) (by omega : 0 < p) (by omega : j ≠ 0)
  refine mem_restricted.mpr ⟨↑j,mem_image.mpr ⟨j,mem_range.mpr hj.2.1,rfl⟩,
    ↑(m-2),mem_image.mpr ⟨m-2,mem_range.mpr (by omega),rfl⟩,?_,?_⟩
  · rw [cutEnds,ite_eq_right hzero]
    exact cast_ne (by omega) (by omega) (by omega)
  rw [← Nat.cast_add,hj.2.2]

/-- Every admissible (p,m,n) with n ≥ 2 admits a choice attaining equality. -/
theorem sharp_for_sizes (hn : 2 ≤ n) (hm : n ≤ m) (hcap : m+2*n ≤ p) :
    ∃ (A B : Finset (ZMod p)) (f : ZMod p → ZMod p), A.card=m ∧ B.card=n ∧
      ValidMap A B f ∧ (restricted A B f).card+3=m+n := by
  refine ⟨segment p m,segment p n,cutEnds m,segment_card (by omega),segment_card (by omega),
    cut_ends_valid p n (by omega),?_⟩
  rw [segment_totals hn hm hcap,card_image_of_injOn,card_range]
  · omega
  intro i hi j hj he
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  by_contra hne
  exact cast_ne (by omega : i+1 < p) (by omega : j+1 < p) (by omega) he

end Ouyang
