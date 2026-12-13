module

public import Ouyang.Common
public import Mathlib.Algebra.BigOperators.Intervals

/-!
Summing two sequences of layers in opposite orders yields a set with small growth under
addition by B. This gives a bound on directions independent of the row count.
-/
public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} [NeZero p] {C X Y B : Finset (ZMod p)}

theorem atLeast_total (hm : 1 ≤ C.card) (X : Finset (ZMod p)) :
    (∑ i ∈ Ico 2 (C.card+1), (atLeast C X i).card) + (X-C).card =
      C.card * X.card := by
  have hset : Ico 1 (C.card+1) = insert 1 (Ico 2 (C.card+1)) := by
    ext i
    simp only [mem_Ico,mem_insert]
    omega
  rw [← atLeast_one, add_comm, ← sum_insert (f := fun i => (atLeast C X i).card)
    (show 1 ∉ Ico 2 (C.card+1) by simp), ← hset, ← hits_sum]
  simp only [atLeast, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have hle := hits_le C X u
  have he : (Ico 1 (C.card+1)).filter (fun i => i ≤ hits C X u) =
      Ico 1 (hits C X u+1) := by
    ext i
    simp only [mem_Ico,mem_filter]
    omega
  rw [← card_filter,he,Nat.card_Ico,Nat.add_sub_cancel]

theorem opposite_layers (h : Avoids X B Y) {i j : ℕ} (hij : C.card + 2 ≤ i+j) :
    Disjoint (B + atLeast C X i) (atLeast C Y j) := by
  rw [disjoint_left]
  intro z hz hy
  obtain ⟨b,hb,u,hu,rfl⟩ := mem_add.mp hz
  let U := C.filter fun a => a+u ∈ X
  let V := C.filter fun a => a+(b+u) ∈ Y
  have hi : i ≤ U.card := mem_atLeast.mp hu
  have hj : j ≤ V.card := mem_atLeast.mp hy
  have hsub : U ∪ V ⊆ C := union_subset (filter_subset _ _) (filter_subset _ _)
  have he := card_union_add_card_inter U V
  have hc := card_le_card hsub
  have hcount : (U ∩ V).card ≤ hits X Y b := by
    unfold hits
    apply card_le_card_of_injOn (fun a => a+u)
    · intro a ha
      obtain ⟨hu,hv⟩ := mem_inter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp hu).2,by
        rw [show a+u+b = a+(b+u) by abel]
        exact (mem_filter.mp hv).2⟩
    · exact fun _ _ _ _ he => add_right_cancel he
  have h₀ : hits X Y b ≤ 1 := h b hb
  omega

theorem expansion_cost (hp : p.Prime) (hb : B.Nonempty) (h : Avoids X B Y)
    (hm : 2 ≤ C.card) (hx : Twice C X) (hy : Twice C Y)
    {t : ℕ} (hno : ∀ d : ZMod p, d ≠ 0 → 2*t+4 ≤ loss B B d) :
    C.card * X.card + C.card * Y.card + (C.card-1) * (B.card+t+1) ≤
      (C.card-1) * p + (X-C).card + (Y-C).card := by
  let I := Ico 2 (C.card+1)
  have hstep (i) (hi : i ∈ I) : (atLeast C X i).card +
      (atLeast C Y (C.card+2-i)).card + (B.card+t+1) ≤ p := by
    have hi' := mem_Ico.mp hi
    have hu := hx.many (show i ≤ C.card by omega)
    have hv := hy.many (show C.card+2-i ≤ C.card by omega)
    have hdis := opposite_layers (C := C) h (show C.card+2 ≤ i+(C.card+2-i) by omega)
    have hle := card_le_univ ((B + atLeast C X i) ∪ atLeast C Y (C.card+2-i))
    rw [card_union_of_disjoint hdis,ZMod.card] at hle
    have hg := growth_of_no_direction hp hb hu hno
    omega
  have hsum := sum_le_sum hstep
  have hi : I.card = C.card - 1 := by unfold I; rw [Nat.card_Ico]; omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hi] at hsum
  have hrev : (∑ i ∈ I, (atLeast C Y (C.card+2-i)).card) =
      ∑ i ∈ I, (atLeast C Y i).card := by
    unfold I
    rw [sum_Ico_reflect (fun j => (atLeast C Y j).card) 2
      (show C.card+1 ≤ C.card+2+1 by omega),
      show C.card+2+1-(C.card+1) = 2 by omega,show C.card+2+1-2 = C.card+1 by omega]
  rw [hrev] at hsum
  have h₁ := atLeast_total (show 1 ≤ C.card by omega) X
  have h₂ := atLeast_total (show 1 ≤ C.card by omega) Y
  unfold I at hsum
  omega

omit [NeZero p] in
theorem cost_numeric {x y n m t u v : ℕ} (hm : 2 ≤ m) (he : x+y+n=p+4)
    (h : m*x + m*y + (m-1)*(n+t+1) ≤ (m-1)*p+u+v) :
    x+y+(m-1)*(t+5) ≤ u+v := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  rw [ha,Nat.add_sub_cancel_left] at h ⊢
  nlinarith [congrArg (fun k => a*k) he]

theorem bounded_direction (hp : p.Prime) (hn : 4 ≤ B.card)
    (hx : B.card ≤ X.card) (hy : X.card ≤ Y.card)
    (he : X.card + Y.card + B.card = p+4) (h : Avoids X B Y)
    (hbig : 4096 ≤ X.card) :
    ∃ d : ZMod p, d ≠ 0 ∧ loss B B d ≤ 745 := by
  obtain ⟨C,hC,hm,ht,ht'⟩ := common_twice hp hn hx hy he h
  by_contra! hno
  have cost := expansion_cost hp (show B.Nonempty from card_pos.mp (by omega)) h
    (show 2 ≤ C.card by omega) ht ht' (t := 371) (fun d hd => hno d hd)
  have h₁ := cost_numeric (show 2 ≤ C.card by omega) he cost
  have h₂ := (card_le_card (Finset.sub_subset_sub (Subset.refl X) hC)).trans
    (small_difference hp hn hx hy he h)
  have h₃ := card_le_univ (Y-C)
  rw [ZMod.card] at h₃
  omega

end Ouyang
