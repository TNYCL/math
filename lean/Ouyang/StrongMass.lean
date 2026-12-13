module

public import Ouyang.Davenport
public import Ouyang.Transfer

/-! All but two exceptional directions have one fewer representation. -/
public section

namespace Ouyang
open Finset
open scoped Pointwise
variable {p : ℕ} [NeZero p] {A B T C X D : Finset (ZMod p)}

theorem mass_as_hits (B C : Finset (ZMod p)) :
    difference_mass B C = ∑ d ∈ C, hits B B d := by
  have hh := hits_weighted B B (fun d => if d ∈ C then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hh
  rw [← sum_filter, show (univ.filter fun d => d ∈ C) = C by ext; simp,
    sum_comm (s := B)] at hh
  exact hh.symm

omit [NeZero p] in
theorem mass_cap (B C : Finset (ZMod p)) :
    difference_mass B C ≤ B.card * B.card := by
  have h : (∑ b ∈ B, ∑ c ∈ B, (1 : ℕ)) = B.card * B.card := by simp
  rw [← h, difference_mass]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> omega

theorem strong_pair_count (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (hzero : (0 : ZMod p) ∉ C) :
    difference_mass B C ≤ C.card * (B.card-3) + 2 := by
  let U := C.filter fun d => loss B B d ≤ 2
  have hU : U.card ≤ 2 := by
    by_cases he : U.Nonempty
    · obtain ⟨v,hv⟩ := he
      have hv' : v ≠ 0 := fun e => hzero (e ▸ (mem_filter.mp hv).1)
      have hsub : U ⊆ {v,-v} := by
        intro u hu
        have hu' : u ≠ 0 := fun e => hzero (e ▸ (mem_filter.mp hu).1)
        simp only [mem_insert, mem_singleton]
        exact unique_two_direction hp ho hn hv' hu' (mem_filter.mp hv).2 (mem_filter.mp hu).2
      have hle := card_le_card hsub
      have hc := card_insert_le v ({-v} : Finset (ZMod p))
      rw [card_singleton] at hc
      omega
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hdom (d) (hd : d ∈ C) :
      hits B B d ≤ (B.card - 3) + (if loss B B d ≤ 2 then 1 else 0) := by
    have h₁ := hits_loss B B d
    have h₂ : 2 ≤ loss B B d := by
      by_contra! h
      exact no_run_obstruction hp ho (.inr ⟨fun e => hzero (e ▸ hd), by omega⟩)
    split <;> omega
  have hle := sum_le_sum hdom
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at hle
  rw [mass_as_hits]
  unfold U at hU
  omega

theorem strong_layer_mass (hp : p.Prime) (ho : Obstruction A B T)
    (hn : 8 ≤ B.card) (hbig : 29 ≤ p) (hsub : B ⊆ layer X D 1)
    (i : ℕ) :
    let C := (layer X X i).erase 0
    let H := (layer X D (i+1)).card
    B.card ≤ H ∧
    (C.card = 0 ∧ difference_mass B C = 0 ∨
      B.card + 4 ≤ H ∧
      difference_mass B C + 2 * (B.card-4) ≤ (H - B.card) * (B.card-3)) := by
  have hbase := card_le_card (hsub.trans (layer_mono X D (show 1 ≤ i+1 by omega)))
  dsimp only
  refine ⟨hbase, ?_⟩
  by_cases hz : ((layer X X i).erase 0).card = 0
  · left
    exact ⟨hz, by rw [mass_as_hits,card_eq_zero.mp hz,sum_empty]⟩
  right
  have hp₀ : 3 * B.card ≤ p := by
    have := ho.2.2.1
    have := ho.2.2.2.1
    omega
  have he := direction_even hp (by omega) X i
  have h₀ : 0 ∈ layer X X i := mem_layer.mpr (by rw [loss_zero]; omega)
  have hsz := card_erase_of_mem h₀
  have hstrong := (strong_growth hp ho hn (Q := layer X X i) (by omega)).trans
    (card_le_card (basic_transfer (i := i) hsub))
  refine ⟨by omega,?_⟩
  by_cases he' : p - 3 ≤ (layer X D (i+1)).card
  · have hle := mass_cap B ((layer X X i).erase 0)
    by_cases h8 : B.card = 8
    · rw [h8] at hle ⊢
      omega
    by_cases h9 : B.card = 9
    · rw [h9] at hle ⊢
      omega
    have h₁ : 2 * (B.card-3) + 3 ≤ (layer X D (i+1)).card - B.card := by omega
    have h₂ := Nat.mul_le_mul_right (B.card-3) h₁
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show 10 ≤ B.card by omega)
    have heq : B.card - 3 = q + 7 := by omega
    rw [heq] at h₂ ⊢
    have hsub' : B.card - 4 = q + 6 := by omega
    rw [hsub']
    rw [hq] at hle
    nlinarith
  · have hle := strong_pair_count hp ho hn (notMem_erase 0 (layer X X i))
    have h₁ : ((layer X X i).erase 0).card + 2 ≤ (layer X D (i+1)).card - B.card := by omega
    have h₂ := Nat.mul_le_mul_right (B.card-3) h₁
    rw [add_mul] at h₂
    omega

/--
Extra directions in the one-step layer require at least two more positions than an arithmetic
progression.
-/
theorem strong_jump (hp : p.Prime) (ho : Obstruction A B T) (hn : 8 ≤ B.card)
    (hsub : B ⊆ layer X D 1) {k : ℕ} (hstep : D.card + 2 ≤ X.card + k) :
    min (p-3) (3 * B.card + 2) ≤ (layer X D (1+k)).card := by
  have hdiff := many_directions hp (B := B)
    (by have := ho.2.2.1; have := ho.2.2.2.1; omega) (by omega)
    (fun _ h => no_run_obstruction hp ho (.inr h))
  have h₀ : (B + (-B)) ⊆ layer X X k := by
    intro z hz
    obtain ⟨v,hv,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_neg.mp hy
    have h₁ := mem_layer.mp (hsub hv)
    have h₂ := mem_layer.mp (hsub hw)
    have h₃ := triangle_diff (shifted X v) D (shifted X w)
    have h₄ := hits_loss X D w
    rw [hits_inter,inter_comm] at h₄
    have h₅ := card_sdiff_add_card_inter D (shifted X w)
    rw [mem_layer, ← sub_eq_add_neg, loss_between]
    unfold loss at *
    omega
  have hle := card_le_card h₀
  have hstrong := (strong_growth hp ho hn (Q := layer X X k) (by omega)).trans
    (card_le_card (basic_transfer (i := k) hsub))
  rw [Nat.add_comm 1 k]
  omega

end Ouyang
