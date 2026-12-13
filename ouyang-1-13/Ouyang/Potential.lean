module

public import Ouyang.Box

/-! Yönlü sınır çizgileri üzerinde bir tamsayı yüksekliği. -/
@[expose] public section
namespace Ouyang
open Finset
variable {p r s : ℕ} {a b z : ZMod p} {P N R S : Finset (ZMod p)}
  {u v f : ℤ}

def gridPoint (a b c : ZMod p) (x y : ℕ → ℤ) (j : ℕ) :=
  c + (x j : ZMod p)*a + (y j : ZMod p)*b

/-- Her iki eksende birim artışın ve azalışın izinli olduğu başlangıçlar. -/
def CanStep (P N R S : Finset (ZMod p)) (z : ZMod p) (u v : ℤ) : Prop :=
  -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 ∧
    (0 < u → z ∈ P) ∧ (u < 0 → z ∈ N) ∧ (0 < v → z ∈ R) ∧ (v < 0 → z ∈ S)

def Reaches (a b : ZMod p) (P N R S : Finset (ZMod p)) (z : ZMod p) (f : ℤ) : Prop :=
  ∃ (c : ZMod p) (x y : ℕ → ℤ) (n : ℕ),
    (∀ i < n, CanStep P N R S (gridPoint a b c x y i) (x (i+1)-x i) (y (i+1)-y i)) ∧
    gridPoint a b c x y n = z ∧ y n-y 0=f

theorem Reaches.step (h : Reaches a b P N R S z f) (hs : CanStep P N R S z u v) :
    Reaches a b P N R S (z+u*a+v*b) (f+v) := by
  obtain ⟨c,x,y,n,hl,hz,hf⟩ := h
  let x' (j) := if j ≤ n then x j else x n+u
  let y' (j) := if j ≤ n then y j else y n+v
  have hw (i) (hi : i ≤ n) : gridPoint a b c x' y' i = gridPoint a b c x y i := by
    simp [gridPoint,x',y',hi]
  refine ⟨c,x',y',n+1,?_,?_,?_⟩
  · intro i hi
    rw [hw _ (by omega)]
    by_cases he : i=n
    · subst i
      rw [hz]
      simpa [x',y'] using hs
    · have h₁ : i ≤ n := by omega
      have h₂ : i+1 ≤ n := by omega
      simpa only [x',y',ite_eq_left h₁,ite_eq_left h₂] using hl i (by omega)
  · rw [← hz]
    simp only [gridPoint,x',y',Nat.not_succ_le_self,ite_false,Int.cast_add,add_mul]
    abel
  · simp [y']
    omega

theorem height_bound (h : FreeBox a b r s) (hp : P.card ≤ r) (hn : N.card ≤ r)
    (hr : R.card ≤ s) (hs : S.card ≤ s) (hh : Reaches a b P N R S z f) : f ≤ s := by
  obtain ⟨c,x,y,n,hl,_,rfl⟩ := hh
  let w := gridPoint a b c x y
  have h₁ : Lane w P x n := by
    intro i hi
    have hm := hl i hi
    unfold CanStep at hm
    exact ⟨by omega,fun h => hm.2.2.2.2.1 (by omega)⟩
  have h₂ : Lane w N (-x) n := by
    intro i hi
    have hm := hl i hi
    unfold CanStep at hm
    simp only [Pi.neg_apply]
    exact ⟨by omega,fun h => hm.2.2.2.2.2.1 (by omega)⟩
  have h₃ : Lane w R y n := by
    intro i hi
    have hm := hl i hi
    unfold CanStep at hm
    exact ⟨by omega,fun h => hm.2.2.2.2.2.2.1 (by omega)⟩
  have h₄ : Lane w S (-y) n := by
    intro i hi
    have hm := hl i hi
    unfold CanStep at hm
    simp only [Pi.neg_apply]
    exact ⟨by omega,fun h => hm.2.2.2.2.2.2.2 (by omega)⟩
  have hspan := box_spans (z := c) h hp hn hr hs (fun _ => rfl) h₁ h₂ h₃ h₄
  exact hspan.2 n le_rfl 0 (Nat.zero_le _)

theorem height_function (h : FreeBox a b r s) (hp : P.card ≤ r) (hn : N.card ≤ r)
    (hr : R.card ≤ s) (hs : S.card ≤ s) :
    ∃ F : ZMod p → ℤ, (∀ z, 0 ≤ F z ∧ F z ≤ s) ∧
    ∀ z u v, CanStep P N R S z u v → F z+v ≤ F (z+u*a+v*b) := by
  classical
  let H (z : ZMod p) := (range (s+1)).filter fun i : ℕ => Reaches a b P N R S z (i : ℤ)
  have h₀ (z) : (H z).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),z,fun _ => 0,fun _ => 0,0,?_,?_,?_⟩⟩
    · intro i hi
      omega
    · simp [gridPoint]
    · simp
  let F (z) : ℤ := (H z).max' (h₀ z)
  have hrch (z) : Reaches a b P N R S z (F z) :=
    (mem_filter.mp (max'_mem (H z) (h₀ z))).2
  have hb (z) : 0 ≤ F z ∧ F z ≤ s :=
    ⟨Int.natCast_nonneg _,height_bound h hp hn hr hs (hrch z)⟩
  refine ⟨F,hb,?_⟩
  intro z u v hm
  let w := z+u*a+v*b
  have hh : Reaches a b P N R S w (F z+v) := (hrch z).step hm
  change F z+v ≤ F w
  by_cases hl : F z+v < 0
  · exact hl.le.trans (hb w).1
  have hmax := height_bound h hp hn hr hs hh
  have hmem : (F z+v).toNat ∈ H w := mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rwa [Int.toNat_of_nonneg (by omega)]⟩
  have := le_max' (H w) _ hmem
  unfold F at *
  omega

end Ouyang
