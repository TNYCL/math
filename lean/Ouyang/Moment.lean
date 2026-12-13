module

public import Ouyang.Distribution

/-! Cancellation of common terms in the second moment. -/
public section

namespace Ouyang
open Finset

variable {x y n c g L r : ℕ}

theorem weight_identity (r : ℕ) (h : g ≤ c) (hc : c ≤ x) :
    weight r c x g + (c + x + r) * g = c * (x + r) + g * g := by
  unfold weight
  have h₁ := Nat.sub_add_cancel h
  have h₂ := Nat.sub_add_cancel (show g ≤ x + r by omega)
  nlinarith [congrArg (fun z => z * (x + r - g)) h₁,
    congrArg (fun z => c * z) h₂, congrArg (fun z => g * z) h₂]

theorem weight_low (h : g ≤ r) (hc : r ≤ c) :
    c * (x + r) ≤ weight r c x g + r * (c + x) := by
  have hl : (c-r)*x ≤ weight r c x g := Nat.mul_le_mul (by omega) (by omega)
  nlinarith [congrArg (fun z => z*x) (Nat.sub_add_cancel hc)]

variable {p : ℕ} [NeZero p] {A B T : Finset (ZMod p)}

theorem weight_sum (r : ℕ) (hmax : ∀ b, hits A T b ≤ c) (hc : c ≤ A.card) :
    (∑ b : ZMod p, weight r c A.card (hits A T b)) +
      (c + A.card + r) * (A.card * T.card) =
    p * (c * (A.card + r)) + ∑ b : ZMod p, hits A T b * hits A T b := by
  rw [← hits_sum, mul_sum, ← sum_add_distrib]
  simp_rw [weight_identity r (hmax _) hc, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
    ZMod.card]

omit [NeZero p] in
theorem weight_on_rows (h : ∀ b ∈ B, hits A T b ≤ r) (hc : r ≤ c) :
    B.card * (c * (A.card + r)) ≤
    (∑ b ∈ B, weight r c A.card (hits A T b)) + B.card * (r * (c + A.card)) := by
  rw [← sum_const_nat (s := B) (m := c * (A.card + r)) (f := fun _ => c * (A.card + r))
    (fun _ _ => rfl), ← sum_const_nat (s := B) (m := r * (c + A.card))
    (f := fun _ => r * (c + A.card)) (fun _ _ => rfl), ← sum_add_distrib]
  exact sum_le_sum fun b hb => weight_low (h b hb) hc

theorem moment_with_gain {gain : ℕ} (hL : L + c = T.card + r)
    (h₁ : (∑ u ∈ (univ : Finset (ZMod p)).erase 0, excess A T r c u) + gain ≤
      ∑ v ∈ Bᶜ, weight r c A.card (hits A T v)) :
    (∑ b : ZMod p, hits A T b * hits A T b) + A.card * L + gain ≤
      A.card * T.card + A.card * A.card * L +
      ∑ v ∈ Bᶜ, weight r c A.card (hits A T v) := by
  rw [hits_energy]
  have hdom (u : ZMod p) : hits A A u * hits T T u ≤ hits A A u * L + excess A T r c u := by
    unfold excess
    rw [Nat.mul_comm _ (hits A A u), ← Nat.left_distrib]
    have := hits_loss T T u
    exact Nat.mul_le_mul_left _ (by omega)
  have hu := (sum_le_sum (s := univ.erase (0 : ZMod p)) (fun u _ => hdom u))
  rw [sum_add_distrib] at hu
  have h₂ : (∑ u : ZMod p, hits A A u * L) = A.card * A.card * L := by
    rw [← sum_mul, hits_sum]
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), hits_zero] at h₂
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), hits_zero, hits_zero]
  omega

theorem moment_upper (hp : p.Prime) (hb : B.Nonempty) (h : ∀ b ∈ B, hits A T b ≤ r)
    (hc : r < c) (hmax : ∃ b, hits A T b = c) (hL : L + c = T.card + r) :
    (∑ b : ZMod p, hits A T b * hits A T b) + A.card * L ≤
      A.card * T.card + A.card * A.card * L +
      ∑ v ∈ Bᶜ, weight r c A.card (hits A T v) := by
  exact moment_with_gain (B := B) (gain := 0) hL (excess_sum hp hb h hc hmax)

end Ouyang
